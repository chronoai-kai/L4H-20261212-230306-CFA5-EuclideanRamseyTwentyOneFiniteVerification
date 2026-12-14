import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 358142400 (.node 133024320 (.node 77597520 (.leaf 0) (.leaf 116396280)) (.node 322328160 (.leaf 310390080) (.leaf 349188840))) (.node 532097280 (.node 465585120 (.leaf 365816880) (.leaf 517316800)) (.node 677214720 (.leaf 620780160) (.leaf 724243520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1068107040 (.node 931170240 (.node 892371480 (.leaf 804192480) (.leaf 895356000)) (.node 1013332320 (.leaf 985944960) (.leaf 1040719680))) (.node 1241560320 (.node 1134863730 (.leaf 1130706720) (.leaf 1163962800)) (.node 1396755360 (.leaf 1330243200) (.leaf 1468383840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 756575820 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1784742960 (.node 1629547920 (.node 1542250710 (.leaf 1529779680) (.leaf 1577816240)) (.node 1729316160 (.leaf 1707145440) (.leaf 1777688640))) (.node 1928852640 (.node 1904666400 (.leaf 1862340480) (.leaf 1920538620)) (.node 2041411680 (.leaf 2017535520) (.leaf 2056334280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4785180400 (.node 2327925600 (.node 2172730560 (.leaf 2128389120) (.leaf 2224462240)) (.node 4698177120 (.leaf 4689107280) (.leaf 4714049340))) (.node 4952132640 (.node 4870736640 (.leaf 4825154880) (.leaf 4921899840)) (.node 5092337250 (.leaf 5088180240) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2095133040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1513151640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5587021440 (.node 5443764480 (.node 5224899680 (.leaf 5199033840) (.leaf 5431826400)) (.node 5487253200 (.leaf 5470625160) (.leaf 5535289760))) (.node 5819814000 (.node 5742216480 (.leaf 5638753120) (.leaf 5798651040)) (.node 5878012140 (.leaf 5845679840) (.leaf 5886326160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6271705440 (.node 6052606560 (.node 6013807800 (.leaf 5925628800) (.leaf 6016792320)) (.node 6216930720 (.leaf 6189543360) (.leaf 6244318080))) (.node 6492325840 (.node 6362996640 (.leaf 6285399120) (.leaf 6451679520)) (.node 6556990440 (.leaf 6518191680) (.leaf 6589820160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5897411520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6906179280 (.node 6772147200 (.node 6692786100 (.leaf 6684472080) (.leaf 6750984240)) (.node 6850752480 (.leaf 6828581760) (.leaf 6899124960))) (.node 7071074010 (.node 6983776800 (.leaf 6932045120) (.leaf 7041974940)) (.node 7127033760 (.leaf 7100173080) (.leaf 7138971840))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7648898400 (.node 7345898560 (.node 7242435200 (.leaf 7216569360) (.leaf 7249825440)) (.node 7552825280 (.leaf 7449361920) (.leaf 7604556960))) (.node 7735875840 (.node 7700061600 (.leaf 7682154480) (.leaf 7720953240)) (.node 7759752000 (.leaf 7745643360) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7162848000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6663687030 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5121436320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 8247507840 (.node 7992544560 (.node 7872621120 (.leaf 7856748900) (.leaf 7914947040)) (.node 8047971360 (.leaf 7999598880) (.leaf 8070142080))) (.node 8447044320 (.node 8273089440 (.leaf 8264135880) (.leaf 8380532160)) (.node 8613324720 (.leaf 8535727200) (.leaf 8639190560))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8949580640 (.node 8791342560 (.node 8671522860 (.leaf 8646580800) (.leaf 8719139520)) (.node 8846117280 (.leaf 8818729920) (.leaf 8873504640))) (.node 9045653760 (.node 8973095040 (.leaf 8962513560) (.leaf 9020711700)) (.node 9053044000 (.leaf 9049810770) (.leaf 9078909840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8642423790 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 9644263200 (.node 9419145120 (.node 9259970720 (.leaf 9245190240) (.leaf 9311702400)) (.node 9444726720 (.leaf 9428098680) (.leaf 9466897440))) (.node 9835485660 (.node 9777287520 (.leaf 9699690000) (.leaf 9819613440)) (.node 9932482560 (.leaf 9843799680) (.leaf 9946591200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 10442409120 (.node 10087677600 (.node 10010080080 (.leaf 9992172960) (.leaf 10043336160)) (.node 10242872640 (.leaf 10139409280) (.leaf 10346336000))) (.node 10553262720 (.node 10475665200 (.leaf 10449799360) (.leaf 10529386560)) (.node 10592061480 (.leaf 10565200800) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 9971281320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9156507360 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 10941250320 (.node 10793109600 (.node 10708457760 (.leaf 10621160550) (.leaf 10760189440)) (.node 10863652800 (.leaf 10841482080) (.leaf 10920087360))) (.node 11102414400 (.node 11007762480 (.leaf 10999448460) (.leaf 11018847840)) (.node 11138228640 (.leaf 11135244120) (.leaf 11174042880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 11675442240 (.node 11420529120 (.node 11393141760 (.leaf 11329237920) (.leaf 11406835440)) (.node 11475303840 (.leaf 11447916480) (.leaf 11639628000))) (.node 11805908400 (.node 11766605760 (.leaf 11678426760) (.leaf 11794823040)) (.node 11846554720 (.leaf 11814222420) (.leaf 11872420560))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 11240555040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 12221609400 (.node 12105213120 (.node 12020561280 (.leaf 11950018080) (.leaf 12053481440)) (.node 12192510330 (.leaf 12156944800) (.leaf 12204981360))) (.node 12371261760 (.node 12260408160 (.leaf 12248470080) (.leaf 12338005680)) (.node 12493200720 (.leaf 12467334880) (.leaf 12570798240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 12978185220 (.node 12821497920 (.node 12740101920 (.leaf 12604054320) (.leaf 12770334720)) (.node 12867079680 (.leaf 12842389560) (.leaf 12907054160))) (.node 13113980880 (.node 13003127280 (.leaf 12994057440) (.leaf 13036383360)) (.node 13346773440 (.leaf 13169407680) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 12599897310 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 11893583520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 10608689520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7848434880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 13792959180 (.node 13568480640 (.node 13501968480 (.leaf 13394525760) (.leaf 13553700160)) (.node 13760626880 (.leaf 13657163520) (.leaf 13768017120))) (.node 13931739360 (.node 13864090240 (.leaf 13840575840) (.leaf 13928754840)) (.node 13994940960 (.leaf 13967553600) (.leaf 14022328320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 14433138720 (.node 14174480320 (.node 14167090080 (.leaf 14077103040) (.leaf 14171247090)) (.node 14277943680 (.leaf 14200346160) (.leaf 14366626560))) (.node 14566163040 (.node 14540581440 (.leaf 14504767200) (.leaf 14549535000)) (.node 14614199600 (.leaf 14578634070) (.leaf 14665931280))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 14049715680 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 15053918880 (.node 14898723840 (.node 14814072000 (.leaf 14765699520) (.leaf 14821126320)) (.node 14956921980 (.leaf 14941049760) (.leaf 14965236000))) (.node 15164772480 (.node 15092717640 (.leaf 15077795040) (.leaf 15131516400)) (.node 15260845600 (.leaf 15209113920) (.leaf 15364308960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 15787568160 (.node 15650822880 (.node 15597101520 (.leaf 15563845440) (.leaf 15635900280)) (.node 15763381920 (.leaf 15674699040) (.leaf 15771695940))) (.node 15962918400 (.node 15907491600 (.leaf 15829894080) (.leaf 15914545920)) (.node 16041523680 (.leaf 15985089120) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 15467772320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 14743528800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 16450674240 (.node 16223850720 (.node 16162454880 (.leaf 16149983850) (.leaf 16179082920)) (.node 16321345040 (.leaf 16295479200) (.leaf 16361991360))) (.node 16651514880 (.node 16596740160 (.leaf 16528271760) (.leaf 16624127520)) (.node 16761064320 (.leaf 16678902240) (.leaf 16796878560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 17160137280 (.node 16935658740 (.node 16916259360 (.leaf 16888042080) (.leaf 16927344720)) (.node 17015019840 (.leaf 16967991040) (.leaf 17071454400))) (.node 17334092160 (.node 17226649440 (.leaf 17174917760) (.leaf 17326417680)) (.node 17369906400 (.leaf 17343045720) (.leaf 17381844480))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 16799863080 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 17861538240 (.node 17725490640 (.node 17692234560 (.leaf 17614637040) (.leaf 17721333630)) (.node 17808630840 (.leaf 17750432700) (.leaf 17821563760))) (.node 18099621540 (.node 17942934240 (.leaf 17907120000) (.leaf 17988516000)) (.node 18128720610 (.leaf 18124563600) (.leaf 18157819680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 18778599840 (.node 18523636560 (.node 18480147840 (.leaf 18468209760) (.leaf 18507008520)) (.node 18675136480 (.leaf 18623404800) (.leaf 18689916960))) (.node 18914395500 (.node 18856197360 (.leaf 18835034400) (.leaf 18882063200)) (.node 18933794880 (.leaf 18922709520) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 18235417200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 17559210240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 16062686640 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 19321782480 (.node 19198539360 (.node 19053175680 (.leaf 19050191160) (.leaf 19088989920)) (.node 19253314080 (.leaf 19225926720) (.leaf 19280701440))) (.node 19554575040 (.node 19488062880 (.leaf 19399380000) (.leaf 19528709200)) (.node 19670971320 (.leaf 19626203520) (.leaf 19700070390))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 20020160160 (.node 19887135840 (.node 19808530560 (.leaf 19787367600) (.leaf 19864965120)) (.node 19942562640 (.leaf 19935508320) (.leaf 19968428480))) (.node 20107457370 (.node 20078358300 (.leaf 20062486080) (.leaf 20086672320)) (.node 20199231360 (.leaf 20175355200) (.leaf 20214153960))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 19729169460 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 20718537840 (.node 20485745280 (.node 20286208800 (.leaf 20278818560) (.leaf 20382281920)) (.node 20640940320 (.leaf 20589208640) (.leaf 20685281760))) (.node 20782026720 (.node 20757336600 (.leaf 20736444960) (.leaf 20772259200)) (.node 20884818240 (.leaf 20796135360) (.leaf 20893132260))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 21283891200 (.node 21084354720 (.node 21028927920 (.leaf 20951330400) (.leaf 21035982240)) (.node 21184122960 (.leaf 21106525440) (.leaf 21235854640))) (.node 21416915520 (.node 21309472800 (.leaf 21300519240) (.leaf 21345287040)) (.node 21572110560 (.leaf 21483427680) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 20909004480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 20252952720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 21985964000 (.node 21800338560 (.node 21678807150 (.leaf 21675573920) (.leaf 21682964160)) (.node 21855113280 (.leaf 21827725920) (.leaf 21882500640))) (.node 22089427360 (.node 22057095060 (.leaf 22009478400) (.leaf 22082037120)) (.node 22231689480 (.leaf 22192890720) (.leaf 22281573600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 22813670880 (.node 22481110080 (.node 22455528480 (.leaf 22348085760) (.leaf 22464482040)) (.node 22680646560 (.leaf 22503280800) (.leaf 22736073360))) (.node 23007664680 (.node 22871869020 (.leaf 22855996800) (.leaf 22982974560)) (.node 23079719520 (.leaf 23028556320) (.leaf 23124060960))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 22296354080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 23628444840 (.node 23478792480 (.node 23279256000 (.leaf 23250156930) (.leaf 23382719360)) (.node 23589646080 (.leaf 23512048560) (.leaf 23601584160))) (.node 23744841120 (.node 23657543910 (.leaf 23645072880) (.leaf 23693109440)) (.node 23829492960 (.leaf 23796572800) (.leaf 23877865440))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 24138797760 (.node 24035831820 (.node 23977633680 (.leaf 23956470720) (.leaf 24003499520)) (.node 24055231200 (.leaf 24044145840) (.leaf 24083448480))) (.node 24402137760 (.node 24174612000 (.leaf 24171627480) (.leaf 24210426240)) (.node 24443218800 (.leaf 24429525120) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 23900036160 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 23245999920 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 21649708080 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 18962012160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 13385572200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 19 28 9976824000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (28 * (maximumGapScale / 10) : ℕ) 8247507840 =
      [0, 1662804000, 1995364800, 3392120160, 5054924160, 5187948480, 10641945600, 11373579360, 12836846880, 14300114400, 16960600800, 17027112960, 17625722400, 20951330400, 22348085760, 23944377600, 25474157280, 29464886880, 29664423360, 39641247360, 39641247360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 28 8247507840 = 9976824000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 19 28 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 19 28 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 19 28 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 19 28 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 19 28 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 19 28 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 19 28 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 19 28 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 19 28 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 19 28 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 19 28 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 19 28 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 19 28 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 19 28 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 19 28 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 19 28 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 19 28 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 19 28 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 19 28 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 19 28 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 19 28 20 phases = true := by
  decide +kernel

theorem exactSample_19_28 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((28 : ℕ) : ℝ)/10) =
      ((9976824000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 19 28 (by decide) 9976824000 8247507840 phases ?_ phasesBound witnessGap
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
