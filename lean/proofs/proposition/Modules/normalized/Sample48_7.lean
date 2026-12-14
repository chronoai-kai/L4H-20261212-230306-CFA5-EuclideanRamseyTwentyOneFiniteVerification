import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 964426320 (.node 631865520 (.node 387987600 (.leaf 161164080) (.leaf 465585120)) (.node 798145920 (.leaf 698377680) (.leaf 931170240))) (.node 1296987120 (.node 1130706720 (.leaf 1065944880) (.leaf 1163962800)) (.node 1396755360 (.leaf 1343034000) (.leaf 1707145440))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2593974240 (.node 2238390000 (.node 1958196240 (.leaf 1903421520) (.leaf 2095133040)) (.node 2391414480 (.leaf 2327925600) (.leaf 2405523120))) (.node 3153281040 (.node 2793510720 (.leaf 2772347760) (.leaf 3026303280)) (.node 3534214320 (.leaf 3420259920) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4423058640 (.node 4057241760 (.node 3890961360 (.leaf 3724680960) (.leaf 3957473520)) (.node 4223522160 (.leaf 4190266080) (.leaf 4325040720))) (.node 5121436320 (.node 4602129840 (.leaf 4556082960) (.leaf 4655851200)) (.node 5217292080 (.leaf 5162517360) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6285399120 (.node 5664618960 (.node 5520509280 (.leaf 5497485840) (.leaf 5587021440)) (.node 6031443600 (.leaf 5853070080) (.leaf 6052606560))) (.node 6793310160 (.node 6518191680 (.leaf 6412376880) (.leaf 6679355760)) (.node 6947020080 (.leaf 6906179280) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3647083440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7682154480 (.node 7449361920 (.node 7216569360 (.leaf 7150057200) (.leaf 7316337600)) (.node 7574711760 (.leaf 7482618000) (.leaf 7604556960))) (.node 8531162640 (.node 8380532160 (.leaf 7914947040) (.leaf 8476387920)) (.node 8779605120 (.leaf 8756581680) (.leaf 8846117280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10010080080 (.node 9544494960 (.node 9290539440 (.leaf 9112165920) (.leaf 9311702400)) (.node 9777287520 (.leaf 9671472720) (.leaf 9938451600))) (.node 10206115920 (.node 10076592240 (.leaf 10052406000) (.leaf 10165275120)) (.node 10409153040 (.leaf 10242872640) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8923714800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11406835440 (.node 10833807600 (.node 10708457760 (.leaf 10575433440) (.leaf 10741713840)) (.node 10941250320 (.leaf 10863652800) (.leaf 11174042880))) (.node 11790258480 (.node 11639628000 (.leaf 11562030480) (.leaf 11735483760)) (.node 12038700960 (.leaf 12015677520) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13197547440 (.node 12803590800 (.node 12549635280 (.leaf 12182810640) (.leaf 12570798240)) (.node 12930568560 (.leaf 12828095280) (.leaf 13036383360))) (.node 13501968480 (.node 13311501840 (.leaf 13269175920) (.leaf 13335688080)) (.node 13692435120 (.leaf 13668248880) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12105213120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10475665200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6983776800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14433138720 (.node 14000809680 (.node 13834529280 (.leaf 13812358560) (.leaf 13967553600)) (.node 14122748640 (.leaf 14092903440) (.leaf 14200346160))) (.node 15049354320 (.node 14821126320 (.leaf 14665931280) (.leaf 14898723840)) (.node 15274773360 (.leaf 15104129040) (.leaf 15297796800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16528271760 (.node 16087191120 (.node 15829894080 (.leaf 15441906480) (.leaf 16062686640)) (.node 16189664400 (.leaf 16170129360) (.leaf 16295479200))) (.node 16927344720 (.node 16594783920 (.leaf 16570597680) (.leaf 16761064320)) (.node 16993856880 (.leaf 16951530960) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15364308960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18080222160 (.node 17351999280 (.node 17226649440 (.leaf 17093625120) (.leaf 17259905520)) (.node 17692234560 (.leaf 17459442000) (.leaf 17925027120))) (.node 18533869200 (.node 18308450160 (.leaf 18157819680) (.leaf 18363224880)) (.node 18623404800 (.leaf 18556892640) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19787367600 (.node 19321782480 (.node 18856197360 (.leaf 18709170480) (.leaf 19088989920)) (.node 19448760240 (.leaf 19429225200) (.leaf 19554575040))) (.node 20186440560 (.node 19853879760 (.leaf 19829693520) (.leaf 20020160160)) (.node 20252952720 (.leaf 20210626800) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18701002320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17071454400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21416915520 (.node 20718537840 (.node 20519001360 (.leaf 20485745280) (.leaf 20611095120)) (.node 21184122960 (.leaf 20951330400) (.leaf 21339318000))) (.node 21792965040 (.node 21622320720 (.leaf 21483427680) (.leaf 21677095440)) (.node 21882500640 (.leaf 21815988480) (.leaf 21960098160))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23088789360 (.node 22688321040 (.node 22348085760 (.leaf 22115293200) (.leaf 22580878320)) (.node 22813670880 (.leaf 22707856080) (.leaf 23046463440))) (.node 46791304560 (.node 23279256000 (.leaf 23112975600) (.leaf 46664326800)) (.node 47045260080 (.leaf 47024097120) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21968266320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 47968961040 (.node 47579217840 (.node 47426193360 (.leaf 47412084720) (.leaf 47489682240)) (.node 47914186320 (.leaf 47722474800) (.leaf 47955267360))) (.node 48420852480 (.node 48114546480 (.leaf 48110462400) (.leaf 48188059920)) (.node 48520620720 (.leaf 48474573840) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 49352022720 (.node 48886437600 (.node 48808840080 (.leaf 48686901120) (.leaf 48853181520)) (.node 49119230160 (.leaf 49019461920) (.leaf 49185742320))) (.node 49923422640 (.node 49656443760 (.leaf 49429620240) (.leaf 49817607840)) (.node 50283192960 (.leaf 50050400400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 48653645040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 47223633600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20330550240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13734761040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 51214363200 (.node 50748778080 (.node 50551799760 (.leaf 50482729440) (.leaf 50685289200)) (.node 51059168160 (.leaf 50981570640) (.leaf 51173282160))) (.node 51447155760 (.node 51369558240 (.leaf 51228056880) (.leaf 51373642320)) (.node 51733669680 (.leaf 51679948320) (.leaf 51779716560))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 52688716080 (.node 52145533440 (.node 52067935920 (.leaf 51945996960) (.leaf 52112277360)) (.node 52444838160 (.leaf 52378326000) (.leaf 52611118560))) (.node 53309496240 (.node 53076703680 (.leaf 52915539600) (.leaf 53182518480)) (.node 53542288800 (.leaf 53409264480) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 51912740880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54325318320 (.node 53995621680 (.node 53810895600 (.leaf 53741825280) (.leaf 53944385040)) (.node 54240666480 (.leaf 54007873920) (.leaf 54318264000))) (.node 54706251600 (.node 54487152720 (.leaf 54473459040) (.leaf 54541927440)) (.node 54992765520 (.leaf 54939044160) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 56103006960 (.node 55371373200 (.node 55205092800 (.leaf 55171836720) (.leaf 55327031760)) (.node 55637421840 (.leaf 55404629280) (.leaf 55947811920))) (.node 56668360320 (.node 56335799520 (.leaf 56174635440) (.leaf 56568592080)) (.node 56822547600 (.leaf 56801384640) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 55038812400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 53563451760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 57732554880 (.node 57266969760 (.node 57203480880 (.leaf 57069991440) (.leaf 57254717520)) (.node 57577359840 (.leaf 57499762320) (.leaf 57584414160))) (.node 58198140000 (.node 57801023280 (.leaf 57746248560) (.leaf 57965347440)) (.node 58297908240 (.leaf 58251861360) (.leaf 58430932560))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59594895360 (.node 58896517680 (.node 58630469040 (.leaf 58586127600) (.leaf 58663725120)) (.node 59206907760 (.leaf 59147217360) (.leaf 59362102800))) (.node 60060480480 (.node 59876696880 (.leaf 59827687920) (.leaf 59927456160)) (.node 60329087280 (.leaf 60081643440) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 58464188640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 61457235840 (.node 61060119120 (.node 60843510000 (.leaf 60526065600) (.leaf 60991650720)) (.node 61224443280 (.leaf 61114893840) (.leaf 61390723680))) (.node 61723284480 (.node 61557004080 (.leaf 61510957200) (.leaf 61690028400)) (.node 61889564880 (.leaf 61845223440) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 63186552000 (.node 62621198640 (.node 62406313200 (.leaf 62388406080) (.leaf 62466003600)) (.node 63086783760 (.leaf 62853991200) (.leaf 63135792720))) (.node 63552368880 (.node 63340739280 (.leaf 63319576320) (.leaf 63474771360)) (.node 63721672560 (.leaf 63588183120) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61922820960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 60462576720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 57000921120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 64770053040 (.node 64373989680 (.node 64250746560 (.leaf 64102605840) (.leaf 64319214960)) (.node 64649819520 (.leaf 64483539120) (.leaf 64716331680))) (.node 65104319280 (.node 64949124240 (.leaf 64816099920) (.leaf 64982380320)) (.node 65181916800 (.leaf 65148660720) (.leaf 65647501920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 66733867200 (.node 66113087040 (.node 65757772080 (.leaf 65725099440) (.leaf 65880294480)) (.node 66445647840 (.leaf 66345879600) (.leaf 66578672160))) (.node 67044257280 (.node 66847278960 (.leaf 66811464720) (.leaf 66980768400)) (.node 67509842400 (.leaf 67361701680) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 65665409040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 68407756560 (.node 67975427520 (.node 67742634960 (.leaf 67687860240) (.leaf 67908915360)) (.node 68208220080 (.leaf 68075195760) (.leaf 68363415120))) (.node 68984195280 (.node 68906597760 (.leaf 68441012640) (.leaf 68924504880)) (.node 69139390320 (.leaf 69016867920) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70239864240 (.node 69837768000 (.node 69682572960 (.leaf 69604975440) (.leaf 69704743680)) (.node 70070560560 (.leaf 69992963040) (.leaf 70106374800))) (.node 70892181360 (.node 70620797520 (.leaf 70303353120) (.leaf 70768938240)) (.node 71001730800 (.leaf 70946956080) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 69372182880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 67633085520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 72183600720 (.node 71622510960 (.node 71334291600 (.leaf 71234523360) (.leaf 71467315920)) (.node 71700108480 (.leaf 71638847280) (.leaf 72165693600))) (.node 72941668800 (.node 72398486160 (.leaf 72243291120) (.leaf 72631278720)) (.node 73096863840 (.leaf 72963839520) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 74206051920 (.node 73640046480 (.node 73498960080 (.leaf 73365470640) (.leaf 73562448960)) (.node 73928265840 (.leaf 73879893360) (.leaf 74028034080))) (.node 74593387440 (.node 74427107040 (.leaf 74260826640) (.leaf 74493619200)) (.node 74726411760 (.leaf 74641759920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 73329656400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 76355959680 (.node 75442696560 (.node 74959204320 (.leaf 74897943120) (.leaf 75424789440)) (.node 76200764640 (.leaf 75890374560) (.leaf 76338052560))) (.node 77054337360 (.node 76821544800 (.leaf 76588752240) (.leaf 76899142320)) (.node 77187361680 (.leaf 77138989200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 77985507600 (.node 77686202880 (.node 77465147760 (.leaf 77353642080) (.leaf 77519922480)) (.node 77852483280 (.leaf 77752715040) (.leaf 77900855760))) (.node 78683885280 (.node 78218300160 (.leaf 78140702640) (.leaf 78451092720)) (.node 79149470400 (.leaf 78701792400) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77287129920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74881606800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 71168011200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 63785161440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 50304355920 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 48 7 25141596480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (48 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 23279256000 =
      [0, 0, 25141596480, 25141596480, 27236729520, 27236729520, 44696171520, 44696171520, 51214363200, 58663725120, 58663725120, 66345879600, 66345879600, 86831624880, 86831624880, 92418646320, 92418646320, 104291066880, 104291066880, 105455029680, 105455029680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 48 7 23279256000 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 48 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 48 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 48 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 48 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 48 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 48 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 48 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 48 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 48 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 48 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 48 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 48 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 48 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 48 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 48 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 48 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 48 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 48 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 48 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 48 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 48 7 20 phases = true := by
  decide +kernel

theorem exactSample_48_7 :
    ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 48 7 (by decide) 25141596480 23279256000 phases ?_ phasesBound witnessGap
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
