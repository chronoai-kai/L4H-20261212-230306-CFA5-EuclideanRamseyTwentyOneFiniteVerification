import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 465585120 (.node 332560800 (.node 258658400 (.leaf 211629600) .empty) (.leaf 387987600)) (.node 698377680 (.leaf 612612000) (.leaf 775975200))) (.node 1293292000 (.node 1163962800 (.node 1074427200 (.leaf 997682400) .empty) (.leaf 1232431200)) (.node 2036934900 (.leaf 1693036800) (.leaf 2190988800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3142699560 (.node 2793510720 (.node 2686068000 (.node 2660486400 (.leaf 2506996800) .empty) (.leaf 2751184800)) (.node 2948705760 (.leaf 2909907000) (.leaf 3103900800))) (.node 3430627200 (.node 3297894600 (.leaf 3259095840) (.leaf 3325608000)) (.node 3809332800 (.leaf 3724680960) (.leaf 3990729600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2473420950 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5354228880 (.node 4929724800 (.node 4323290400 (.node 4157010000 (.leaf 4118637600) .empty) (.leaf 4914509600)) (.node 5043838800 (.leaf 4988412000) (.leaf 5121436320))) (.node 5730278400 (.node 5587021440 (.leaf 5431826400) (.leaf 5653533600)) (.node 5888282400 (.leaf 5819814000) (.leaf 5949143200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7565758200 (.node 7316337600 (.node 6725118400 (.node 6692786100 (.leaf 6348888000) .empty) (.leaf 7129272150)) (.node 7407036000 (.leaf 7341919200) (.leaf 7449361920))) (.node 7981459200 (.node 7914947040 (.leaf 7759752000) (.leaf 7953745800)) (.node 8086478400 (.leaf 8070142080) (.leaf 8380532160))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6256300050 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4009205200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9699690000 (.node 8979141600 (.node 8774488800 (.node 8665056400 (.leaf 8535727200) .empty) (.leaf 8812861200)) (.node 9585576000 (.leaf 9570360800) (.leaf 9644263200))) (.node 10309384800 (.node 10087677600 (.node 10010080080 (.leaf 9946591200) .empty) (.leaf 10242872640)) (.node 10475665200 (.leaf 10386129600) (.leaf 10544133600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12062887200 (.node 11380969600 (.node 11004739200 (.node 10912151250 (.leaf 10904493600) .empty) (.leaf 11348637300)) (.node 11972188800 (.leaf 11898286400) (.leaf 11997770400))) (.node 12570798240 (.node 12221609400 (.leaf 12105213120) (.leaf 12415603200)) (.node 12725993280 (.leaf 12609597000) (.leaf 13036383360))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10604994400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14241427200 (.node 13468712400 (.node 13320907600 (.node 13282869600 (.leaf 13191578400) .empty) (.leaf 13430340000)) (.node 13634992800 (.leaf 13609411200) (.leaf 14226212000))) (.node 14665931280 (.node 14300114400 (.leaf 14258544300) (.leaf 14602442400)) (.node 14898723840 (.leaf 14743528800) (.leaf 14965236000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16554137600 (.node 15568002450 (.node 15519504000 (.node 15364308960 (.leaf 15131516400) .empty) (.leaf 15560344800)) (.node 16004488500 (.leaf 15660590400) (.leaf 16036820800))) (.node 16761064320 (.node 16653621600 (.leaf 16628040000) (.leaf 16718738400)) (.node 17071454400 (.leaf 16877460600) (.leaf 17226649440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15041980800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13121035200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8465184000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18265262400 (.node 17692234560 (.node 17537039520 (.node 17381844480 (.leaf 17343045720) .empty) (.leaf 17653435800)) (.node 17938720800 (.leaf 17847429600) (.leaf 18124563600))) (.node 18914395500 (.node 18882063200 (.node 18378360000 (.leaf 18290844000) .empty) (.leaf 18897278400)) (.node 19258293600 (.leaf 18955965600) (.leaf 19321782480))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20618769600 (.node 20020160160 (.node 19697832000 (.node 19621087200 (.leaf 19554575040) .empty) (.leaf 19787367600)) (.node 20223853650 (.leaf 20175355200) (.leaf 20316441600))) (.node 21283891200 (.node 20692672000 (.leaf 20660339700) (.leaf 21209988800)) (.node 21374589600 (.leaf 21309472800) (.leaf 21533311800))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19399380000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22594572000 (.node 22192890720 (.node 21921299400 (.node 21882500640 (.leaf 21727305600) .empty) (.leaf 22037695680)) (.node 22348085760 (.leaf 22309287000) (.leaf 22503280800))) (.node 22946695200 (.node 22855996800 (.leaf 22697274600) (.leaf 22921113600)) (.node 23537914400 (.leaf 23034211200) (.leaf 23570246700))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 49423651200 (.node 24276938400 (.node 24055231200 (.node 24006732750 (.leaf 23914144800) .empty) (.leaf 24210426240)) (.node 24443218800 (.leaf 24353683200) (.leaf 49385278800))) (.node 50216680800 (.node 49732956000 (.leaf 49551559200) (.leaf 49759409700)) (.node 50283192960 (.leaf 50244394200) (.leaf 50438388000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23611816800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21636014400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 51343692400 (.node 51035292000 (.node 50791104000 (.node 50748778080 (.leaf 50632381800) .empty) (.leaf 50881802400)) (.node 51068867850 (.leaf 51048082800) (.leaf 51214363200))) (.node 52248996800 (.node 51505353900 (.leaf 51351300000) (.leaf 51849252000)) (.node 52378326000 (.leaf 52309857600) (.leaf 52467861600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 53542288800 (.node 53076703680 (.node 52843911120 (.node 52766313600 (.leaf 52611118560) .empty) (.leaf 52929676800)) (.node 53283630400 (.leaf 53154301200) (.leaf 53330659200))) (.node 54207410400 (.node 54059605600 (.leaf 54041130000) (.leaf 54079502400)) (.node 54415260900 (.leaf 54388807200) (.leaf 54872532000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 52544606400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 55691143200 (.node 55288233000 (.node 55094239200 (.node 55048593600 (.leaf 54939044160) .empty) (.leaf 55249434240)) (.node 55446955200 (.leaf 55404629280) (.leaf 55537653600))) (.node 55870214400 (.node 55724719050 (.leaf 55703934000) (.leaf 55747692000)) (.node 56007151200 (.leaf 55999543600) (.leaf 56161205100))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 57810152400 (.node 57302784000 (.node 57200457600 (.node 57123712800 (.leaf 57034177200) .empty) (.leaf 57266969760)) (.node 57499762320 (.leaf 57422164800) (.leaf 57732554880))) (.node 58198140000 (.node 57965347440 (.leaf 57939481600) (.leaf 57986510400)) (.node 58715456800 (.leaf 58696981200) (.leaf 58735353600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 56904848000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 54900245400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 50593583040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17265448200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 59905285440 (.node 59528383200 (.node 59232773600 (.node 59071112100 (.leaf 59044658400) .empty) (.leaf 59507598150)) (.node 59704444800 (.leaf 59594895360) (.leaf 59750090400))) (.node 60346994400 (.node 60102806400 (.node 60060480480 (.leaf 59944084200) .empty) (.leaf 60193504800)) (.node 60380570250 (.leaf 60359785200) (.leaf 60403543200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 61922820960 (.node 61560699200 (.node 60817056300 (.node 60663002400 (.leaf 60655394800) .empty) (.leaf 61191187200)) (.node 61690028400 (.leaf 61584213600) (.leaf 61856308800))) (.node 62388406080 (.node 62078016000 (.leaf 61958635200) (.leaf 62155613520)) (.node 62621198640 (.leaf 62466003600) (.leaf 62642361600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 60526065600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 64163449350 (.node 63519112800 (.node 63391204800 (.node 63371308000 (.leaf 63221558400) .empty) (.leaf 63401738400)) (.node 63726963300 (.leaf 63700509600) (.leaf 63888624800))) (.node 64405941600 (.node 64250746560 (.leaf 64184234400) (.leaf 64360296000)) (.node 64599935400 (.leaf 64561136640) (.leaf 64716331680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 66216550400 (.node 65015636400 (.node 64987923000 (.node 64871526720 (.leaf 64849356000) .empty) (.leaf 65002845600)) (.node 65472907500 (.leaf 65181916800) (.leaf 65847038400))) (.node 66614486400 (.node 66345879600 (.leaf 66240064800) (.leaf 66512160000)) (.node 66811464720 (.leaf 66733867200) (.leaf 67044257280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64758657600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 62853991200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 68226127200 (.node 68027159200 (.node 67509842400 (.node 67298212800 (.leaf 67277049840) .empty) (.leaf 67877409600)) (.node 68057589600 (.leaf 68047056000) (.leaf 68174964000))) (.node 68840085600 (.node 68544476000 (.node 68382814500 (.leaf 68356360800) .empty) (.leaf 68819300550)) (.node 69016147200 (.leaf 68906597760) (.leaf 69061792800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 70502889600 (.node 69658696800 (.node 69527377920 (.node 69372182880 (.leaf 69255786600) .empty) (.leaf 69643774200)) (.node 69837768000 (.leaf 69671487600) (.leaf 70128758700))) (.node 71168011200 (.node 70872401600 (.leaf 70695424800) (.leaf 70895916000)) (.node 71334291600 (.leaf 71270337600) (.leaf 71389718400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 69216987840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72830815200 (.node 71954064000 (.node 71777706000 (.node 71754883200 (.leaf 71700108480) .empty) (.leaf 71932901040)) (.node 72683010400 (.leaf 72165693600) (.leaf 72713440800))) (.node 73475151750 (.node 73012212000 (.leaf 72881978400) (.leaf 73038665700)) (.node 73717644000 (.leaf 73562448960) (.leaf 73911637800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 75158740800 (.node 74327338800 (.node 74299625400 (.node 74183229120 (.leaf 74144430360) .empty) (.leaf 74314548000)) (.node 74493619200 (.leaf 74338424160) (.leaf 75010936000))) (.node 75823862400 (.node 75528252800 (.leaf 75351276000) (.leaf 75551767200)) (.node 75990142800 (.leaf 75926188800) (.leaf 76045569600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 74028034080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71467315920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 67121854800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 77369292000 (.node 76609915200 (.node 76433557200 (.node 76410734400 (.leaf 76355959680) .empty) (.leaf 76588752240)) (.node 77258030850 (.leaf 76821544800) (.leaf 77338861600))) (.node 78131002950 (.node 77668063200 (.node 77537829600 (.leaf 77486666400) .empty) (.leaf 77694516900)) (.node 78373495200 (.leaf 78169291200) (.leaf 78567489000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 80108028000 (.node 78994275360 (.node 78970399200 (.node 78955476600 (.leaf 78839080320) .empty) (.leaf 78983190000)) (.node 79666787200 (.leaf 79149470400) (.leaf 79814592000))) (.node 80582040000 (.node 80207618400 (.leaf 80184104000) (.leaf 80479713600)) (.node 80701420800 (.leaf 80645994000) (.leaf 81011810880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 78683885280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 82350368100 (.node 81913882050 (.node 81265766400 (.node 81244603440 (.leaf 81089408400) .empty) (.leaf 81477396000)) (.node 82142517600 (.leaf 81994712800) (.leaf 82193680800))) (.node 83223340200 (.node 82900017200 (.leaf 82825142400) (.leaf 83029346400)) (.node 83494931520 (.leaf 83339736480) (.leaf 83611327800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 85260275100 (.node 84839955200 (.node 84470443200 (.node 84322638400 (.leaf 83805321600) .empty) (.leaf 84763879200)) (.node 85135564800 (.leaf 84863469600) (.leaf 85237891200))) (.node 85643157600 (.node 85468125600 (.leaf 85301845200) (.leaf 85615930400)) (.node 85722436800 (.leaf 85667662080) (.leaf 85745259600))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 83650126560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 81066585600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87006219300 (.node 86569733250 (.node 86366039760 (.node 86133247200 (.leaf 85921617600) .empty) (.leaf 86521234800)) (.node 86798368800 (.leaf 86650564000) (.leaf 86849532000))) (.node 87879191400 (.node 87555868400 (.leaf 87403024800) (.leaf 87685197600)) (.node 88150782720 (.leaf 87995587680) (.leaf 88267179000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89893742400 (.node 89126294400 (.node 88655166600 (.node 88461172800 (.leaf 88344776520) .empty) (.leaf 88926757920)) (.node 89495806400 (.leaf 89419730400) (.leaf 89519320800))) (.node 90123976800 (.node 89957696400 (.leaf 89916126300) (.leaf 90072813600)) (.node 90299008800 (.leaf 90271781600) (.leaf 90323513280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88305977760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91505383200 (.node 91177086000 (.node 90789098400 (.node 90577468800 (.leaf 90556305840) .empty) (.leaf 91021890960)) (.node 91306415200 (.leaf 91225584450) (.leaf 91454220000))) (.node 92211719600 (.node 91662070500 (.leaf 91620500400) (.leaf 92058876000)) (.node 92651438880 (.leaf 92535042600) (.leaf 92923030200))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94613547600 (.node 93699005400 (.node 93311017800 (.node 93272219040 (.leaf 93117024000) .empty) (.leaf 93582609120)) (.node 94175172000 (.leaf 94075581600) (.leaf 94571977500))) (.node 95008463550 (.node 94779828000 (.leaf 94728664800) (.leaf 94927632800)) (.node 95212157040 (.leaf 95056962000) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 92961828960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90401110800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85900454640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 76123167120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 58863261600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 10 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 6983776800, 6983776800, 17459442000, 17459442000, 47722474800, 47722474800, 53542288800, 53542288800, 81477396000, 81477396000, 83805321600, 83805321600, 90789098400, 103592689200, 103592689200, 115232317200, 115232317200, 140839498800, 140839498800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 10 24443218800 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 10 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 10 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 10 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 10 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 10 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 10 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 10 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 10 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 10 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 10 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 10 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 10 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 10 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 10 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 10 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 10 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 10 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 10 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 10 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 10 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 10 20 phases = true := by
  decide +kernel

theorem exactSample_61_10 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 10 (by decide) 30263032800 24443218800 phases ?_ phasesBound witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
