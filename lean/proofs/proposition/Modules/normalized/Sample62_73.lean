import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1086365280 (.node 465585120 (.node 402096240 (.node 332560800 (.leaf 159279120) .empty) (.leaf 447678000)) (.node 814773960 (.leaf 543182640) (.leaf 897914160))) (.node 1681279600 (.node 1463267520 (.node 1396755360 (.leaf 1128148560) .empty) (.leaf 1629547920)) (.node 2137458960 (.leaf 2028620880) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3595351760 (.node 3026303280 (.node 2909907000 (.node 2772347760 (.leaf 2638315680) .empty) (.leaf 3000437440)) (.node 3259095840 (.leaf 3181498320) (.leaf 3392120160))) (.node 4190266080 (.node 3724680960 (.leaf 3647083440) (.leaf 3761437680)) (.node 4319595280 (.leaf 4267863600) (.leaf 4522826880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2405523120 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5777488080 (.node 5142599280 (.node 4914509600 (.node 4888643760 (.leaf 4755619440) .empty) (.leaf 5005040040)) (.node 5509423920 (.leaf 5276631360) (.leaf 5587021440))) (.node 6451679520 (.node 6233667440 (.leaf 5886326160) (.leaf 6285399120)) (.node 6828581760 (.leaf 6518191680) (.leaf 7017032880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8175126960 (.node 7582386240 (.node 7467269040 (.node 7449361920 (.leaf 7423496080) .empty) (.leaf 7512850800)) (.node 7755667920 (.leaf 7740352620) (.leaf 8147739600))) (.node 8380532160 (.node 8229901680 (.leaf 8202514320) (.leaf 8257289040)) (.node 8828210160 (.leaf 8768519760) (.leaf 8923714800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7100173080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4733448720 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10010080080 (.node 9511238880 (.node 9466897440 (.node 9389299920 (.leaf 9278446320) .empty) (.leaf 9508680720)) (.node 9835485660 (.leaf 9777287520) (.leaf 9883102320))) (.node 10641945600 (.node 10475665200 (.node 10189151280 (.leaf 10061811760) .empty) (.leaf 10517991120)) (.node 10869621840 (.leaf 10708457760) (.leaf 11018847840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12005444880 (.node 11639628000 (.node 11406835440 (.node 11357826480 (.leaf 11290439160) .empty) (.leaf 11550092400)) (.node 11930618700 (.leaf 11772652320) (.leaf 11975883920))) (.node 12932920000 (.node 12570798240 (.leaf 12230562960) (.leaf 12888242640)) (.node 13136151600 (.leaf 13113980880) (.leaf 13269175920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11251640400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14832211680 (.node 14025751740 (.node 13734761040 (.node 13701504960 (.leaf 13523131440) .empty) (.leaf 13889956080)) (.node 14510736240 (.leaf 14266858320) (.leaf 14665931280))) (.node 15209113920 (.node 14898723840 (.leaf 14846992160) (.leaf 15131516400)) (.node 15352056720 (.leaf 15258494160) (.leaf 15397565040))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16747370640 (.node 16528271760 (.node 15893382960 (.node 15829894080 (.leaf 15804028240) .empty) (.leaf 16120884780)) (.node 16692595920 (.leaf 16665208560) (.leaf 16719983280))) (.node 17718100400 (.node 17304246960 (.leaf 16761064320) (.leaf 17692234560)) (.node 17891771040 (.leaf 17769832080) (.leaf 18263634480))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15480705240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13385572200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9195306120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19250154000 (.node 18898523280 (.node 18569683440 (.node 18442343920 (.leaf 18390612240) .empty) (.leaf 18856197360)) (.node 19011392400 (.leaf 18954215280) (.leaf 19037258240))) (.node 19930624560 (.node 19632172560 (.node 19399380000 (.leaf 19255270320) .empty) (.leaf 19820623680)) (.node 20252952720 (.leaf 20020160160) (.leaf 20356416080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 42601038480 (.node 42162840720 (.node 20951330400 (.node 20633886000 (.leaf 20611095120) .empty) (.leaf 42135453360)) (.node 42217615440 (.leaf 42190228080) (.leaf 42368245920))) (.node 42911428560 (.node 42756233520 (.leaf 42700806720) (.leaf 42815923920)) (.node 43183019880 (.leaf 43092489440) (.leaf 43266160080))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20385977040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 44505704880 (.node 43997793840 (.node 43765001280 (.node 43496394480 (.leaf 43454611200) .empty) (.leaf 43823199420)) (.node 44176865040 (.leaf 44049525520) (.leaf 44463378960))) (.node 44857335600 (.node 44696171520 (.leaf 44629659360) (.leaf 44773769040)) (.node 45140593680 (.leaf 45006561600) (.leaf 45239354160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 46558512000 (.node 45760366080 (.node 45627341760 (.node 45537806160 (.leaf 45394549200) .empty) (.leaf 45737611920)) (.node 45963597680 (.leaf 45918332460) (.leaf 45993158640))) (.node 47101694640 (.node 46875956400 (.leaf 46636109520) (.leaf 46920633760)) (.node 47256889680 (.leaf 47123865360) (.leaf 47373285960))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 45278152920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 43377013680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 49119230160 (.node 48254572080 (.node 47877669840 (.node 47689218720 (.leaf 47644877280) .empty) (.leaf 48013465500)) (.node 48819925440 (.leaf 48653645040) (.leaf 48886437600))) (.node 49385278800 (.node 49246207920 (.leaf 49196827680) (.leaf 49339770480)) (.node 49791742000 (.leaf 49468419000) (.leaf 49817607840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 51291960720 (.node 50680309680 (.node 50625534960 (.node 50515985520 (.leaf 50108598540) .empty) (.leaf 50652922320)) (.node 50748778080 (.leaf 50707697040) (.leaf 51110899840))) (.node 51876926640 (.node 51705814160 (.leaf 51563552040) (.leaf 51757545840)) (.node 52203731580 (.leaf 51879484800) (.leaf 52251348240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 49881096720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 53237867760 (.node 52999106160 (.node 52843911120 (.node 52557397200 (.leaf 52430057680) .empty) (.leaf 52886237040)) (.node 53024972000 (.leaf 53010191520) (.leaf 53076703680))) (.node 53619886320 (.node 53334000720 (.leaf 53242984080) (.leaf 53387093760)) (.node 54007873920 (.leaf 53918338320) (.leaf 54240666480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 55637421840 (.node 55256488560 (.node 54621599760 (.node 54598808880 (.leaf 54373690800) .empty) (.leaf 54939044160)) (.node 55504397520 (.leaf 55279279440) (.leaf 55533958480))) (.node 56258202000 (.node 55959750000 (.leaf 55870214400) (.leaf 56069750880)) (.node 56635104240 (.leaf 56490994560) (.leaf 56640220560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 54344129840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 52378326000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 47510845200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18313014720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 58198140000 (.node 57626740080 (.node 57499762320 (.node 57034177200 (.leaf 56936159280) .empty) (.leaf 57577359840)) (.node 57998603520 (.leaf 57765810960) (.leaf 58172274160))) (.node 59143003920 (.node 59115616560 (.node 58896517680 (.leaf 58261628880) .empty) (.leaf 59129310240)) (.node 59197778640 (.leaf 59170391280) (.leaf 59362102800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 61043382400 (.node 60681260640 (.node 60492809520 (.node 60086346320 (.leaf 60060480480) .empty) (.leaf 60631880400)) (.node 60930389520 (.leaf 60758858160) (.leaf 60991650720))) (.node 61623516240 (.node 61224443280 (.leaf 61058162880) (.leaf 61379638320)) (.node 62000418480 (.leaf 61864622820) (.leaf 62188869600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59996991600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 63659811600 (.node 62957454560 (.node 62754222960 (.node 62621198640 (.leaf 62504802360) .empty) (.leaf 62776393680)) (.node 63002131920 (.leaf 62979341040) (.leaf 63319576320))) (.node 64250746560 (.node 63914490640 (.leaf 63884929680) (.leaf 63959755860)) (.node 64532548080 (.leaf 64340282160) (.leaf 64599935400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 65880294480 (.node 65372383440 (.node 65181916800 (.node 65020752720 (.leaf 64871526720) .empty) (.leaf 65248428960)) (.node 65701223280 (.leaf 65414709360) (.leaf 65828562800))) (.node 66381693840 (.node 66054888900 (.leaf 66007272240) (.leaf 66379135680)) (.node 66501074640 (.leaf 66423477120) (.leaf 66552806320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64638734160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 62367243120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 67660472880 (.node 67147720640 (.node 67062164400 (.node 66966659760 (.leaf 66695068440) .empty) (.leaf 67121854800)) (.node 67605698160 (.leaf 67509842400) (.leaf 67633085520))) (.node 68307988320 (.node 67742634960 (.leaf 67687860240) (.leaf 68150021940)) (.node 68441012640 (.leaf 68377523760) (.leaf 68466878480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 70004048400 (.node 69372182880 (.node 69061792800 (.node 68873341680 (.leaf 68790201480) .empty) (.leaf 69139390320)) (.node 69604975440 (.leaf 69438695040) (.leaf 69656707120))) (.node 70613743200 (.node 70303353120 (.leaf 70245154980) (.leaf 70380950640)) (.node 70885334520 (.leaf 70747775280) (.leaf 70975864960))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 68526778320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72128936880 (.node 71467315920 (.node 71367547680 (.node 71156925840 (.leaf 71134755120) .empty) (.leaf 71382664080)) (.node 71622510960 (.leaf 71570779280) (.leaf 71700108480))) (.node 72631278720 (.node 72295022800 (.leaf 72243291120) (.leaf 72498254400)) (.node 72864071280 (.leaf 72708876240) (.leaf 72980467560))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74209094960 (.node 73752915600 (.node 73562448960 (.node 73484851440 (.leaf 73252058880) .empty) (.leaf 73628961120)) (.node 73861753680 (.leaf 73795241520) (.leaf 74081755440))) (.node 74804009280 (.node 74493619200 (.leaf 74260826640) (.leaf 74762226000)) (.node 75075600600 (.leaf 74992460400) (.leaf 75166131040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73118026800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71001730800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 66611928240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76150554480 (.node 75557813760 (.node 75488278320 (.node 75442696560 (.leaf 75424789440) .empty) (.leaf 75502386960)) (.node 76095779760 (.leaf 75890374560) (.leaf 76123167120))) (.node 76803637680 (.node 76688520480 (.node 76355959680 (.leaf 76177941840) .empty) (.leaf 76743947280)) (.node 77080203200 (.leaf 76899142320) (.leaf 77170733640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 78493418640 (.node 78037239280 (.node 77752715040 (.node 77484108240 (.leaf 77442324960) .empty) (.leaf 77985507600)) (.node 78384580560 (.leaf 78164578800) (.leaf 78451092720))) (.node 78845049360 (.node 78683885280 (.leaf 78617373120) (.leaf 78761482800)) (.node 79128307440 (.leaf 78994275360) (.leaf 79265866680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 77253873840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 81089408400 (.node 79951311440 (.node 79748079840 (.node 79725325680 (.leaf 79615055520) .empty) (.leaf 79906046220)) (.node 80623823280 (.leaf 80546225760) (.leaf 80863670160))) (.node 81498558960 (.node 81244603440 (.leaf 81111579120) (.leaf 81360999720)) (.node 81676932480 (.leaf 81632591040) (.leaf 81865383600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 83372992560 (.node 82807639200 (.node 82589627120 (.node 82242285840 (.leaf 82001179260) .empty) (.leaf 82641358800)) (.node 83106943920 (.leaf 82874151360) (.leaf 83184541440))) (.node 83805321600 (.node 83719555920 (.leaf 83456132760) (.leaf 83779455760)) (.node 83938345920 (.leaf 83868810480) (.leaf 84096312300))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 81942981120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 79382262960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 85279674480 (.node 84736491840 (.node 84640636080 (.node 84613248720 (.leaf 84585861360) .empty) (.leaf 84668023440)) (.node 85124479440 (.leaf 85098613600) (.leaf 85184169840))) (.node 85864640400 (.node 85693527920 (.leaf 85551265800) (.leaf 85745259600)) (.node 85900454640 (.leaf 85867198560) (.leaf 86191445340))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 87225581520 (.node 86873950800 (.node 86545110960 (.node 86417771440 (.leaf 86366039760) .empty) (.leaf 86831624880)) (.node 87012685760 (.leaf 86997905280) (.leaf 87064417440))) (.node 87607600080 (.node 87321714480 (.leaf 87230697840) (.leaf 87374807520)) (.node 87906052080 (.leaf 87646398840) (.leaf 87995587680))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 86239062000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 89469940560 (.node 88609313520 (.node 88361404560 (.node 88331843600 (.leaf 88286578380) .empty) (.leaf 88586522640)) (.node 89244202320 (.leaf 88926757920) (.leaf 89266993200))) (.node 89947463760 (.node 89625135600 (.leaf 89492111280) (.leaf 89857928160)) (.node 90245915760 (.leaf 90057464640) (.leaf 90478708320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 91986317280 (.node 91487476080 (.node 91202951840 (.node 91021890960 (.leaf 90866695920) .empty) (.leaf 91315944720)) (.node 91614453840 (.leaf 91565073600) (.leaf 91753524720))) (.node 92884231440 (.node 92185853760 (.leaf 92159987920) (.leaf 92249342640)) (.node 93103330320 (.leaf 93075942960) (.leaf 93117024000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 90622818000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 88228380240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 84503699280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75347191920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 56878982160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 73 34453298880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (73 * (maximumGapScale / 10) : ℕ) 8147739600 =
      [0, 1862340480, 1862340480, 19088989920, 19088989920, 53076703680, 53076703680, 60060480480, 60991650720, 60991650720, 95444949600, 95444949600, 111274843680, 111740428800, 111740428800, 119189790720, 120586546080, 120586546080, 128501493120, 137813195520, 137813195520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 73 8147739600 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 73 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 73 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 73 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 73 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 73 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 73 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 73 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 73 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 73 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 73 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 73 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 73 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 73 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 73 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 73 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 73 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 73 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 73 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 73 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 73 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 73 20 phases = true := by
  decide +kernel

theorem exactSample_62_73 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((73 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 73 (by decide) 34453298880 8147739600 phases ?_ phasesBound witnessGap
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
