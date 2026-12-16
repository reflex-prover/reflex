    /// The first write to a new location creates the table at version 0. Its put lands, and the store reports
    /// `AlreadyExists` (a lost response). Fails on main: the writer takes its own version 0 for another writer's table
    /// and commits the same actions again as version 1.
    #[cfg(feature = "datafusion")]
    #[tokio::test]
    async fn first_write_with_lost_commit_response_commits_once() {
        let store = Arc::new(LostResponseStore::default());
        store
            .lose_next_create
            .store(true, std::sync::atomic::Ordering::SeqCst);
        let url = Url::parse("memory:///lost_response_v0").unwrap();
        let result = crate::DeltaTableBuilder::from_url(url.clone())
            .unwrap()
            .with_storage_backend(store.clone(), url)
            .build()
            .unwrap()
            .write(vec![get_record_batch(None, false)])
            .await;
        println!(
            "observed: the write reported {:?}",
            result.as_ref().map(|t| t.version()).map_err(|e| e.to_string())
        );
        let log_store = match &result {
            Ok(table) => table.log_store(),
            Err(_) => {
                let url = Url::parse("memory:///lost_response_v0").unwrap();
                crate::DeltaTableBuilder::from_url(url.clone())
                    .unwrap()
                    .with_storage_backend(store.clone(), url)
                    .build_storage()
                    .unwrap()
            }
        };
        for version in 0..2 {
            let Some(bytes) = log_store.read_commit_entry(version).await.unwrap() else {
                println!("observed: v{version} absent");
                continue;
            };
            for line in std::str::from_utf8(&bytes).unwrap().lines() {
                let action: serde_json::Value = serde_json::from_str(line).unwrap();
                if let Some(path) = action["add"]["path"].as_str() {
                    println!("observed: v{version} add {path}");
                } else if let Some(id) = action["metaData"]["id"].as_str() {
                    println!("observed: v{version} metaData id {id}");
                }
            }
        }
        let table = result.expect("the write committed version 0");
        assert_eq!(table.version(), Some(0));
        assert!(log_store.read_commit_entry(1).await.unwrap().is_none());
    }
