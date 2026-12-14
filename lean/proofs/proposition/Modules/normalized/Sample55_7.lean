import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 731633760 (.node 365816880 (.node 310390080 (.leaf 178017840) .empty) (.leaf 698377680)) (.node 902071170 (.leaf 750109360) (.leaf 1097450640))) (.node 1916061840 (.node 1784742960 (.leaf 1363499280) (.leaf 1844433360)) (.node 2095133040 (.leaf 1939938000) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2974571600 (.node 2677114440 (.node 2423781360 (.leaf 2386123740) (.leaf 2560718160)) (.node 2793510720 (.leaf 2732249520) (.leaf 2968105140))) (.node 3569485920 (.node 3358864080 (.leaf 3181498320) (.leaf 3437113680)) (.node 3957473520 (.leaf 3624912720) (.leaf 3990729600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2361181680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5246786160 (.node 5043838800 (.node 4423058640 (.node 4356546480 (.leaf 4161167010) .empty) (.leaf 4622595120)) (.node 5175157680 (.leaf 5103529200) (.leaf 5199033840))) (.node 5645219580 (.node 5587021440 (.leaf 5354228880) (.leaf 5620277520)) (.node 5936210280 (.leaf 5819814000) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7216569360 (.node 6617959920 (.node 6388862480 (.leaf 6233667440) (.leaf 6440594160)) (.node 6828581760 (.leaf 6696209520) (.leaf 6884008560))) (.node 7615642320 (.node 7268301040 (.leaf 7249825440) (.leaf 7420262850)) (.node 7709541840 (.leaf 7682154480) (.leaf 7720953240))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6211885680 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4009205200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9078909840 (.node 8613324720 (.node 8458129680 (.node 8434253520 (.leaf 8362625040) .empty) (.leaf 8505882000)) (.node 8879373360 (.leaf 8846117280) (.leaf 8904315420))) (.node 9647958320 (.node 9311702400 (.leaf 9195306120) (.leaf 9470981520)) (.node 9877055760 (.leaf 9699690000) (.leaf 9955305360))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10980049080 (.node 10679358690 (.node 10508921280 (.leaf 10475665200) (.leaf 10527396880)) (.node 10941250320 (.leaf 10874738160) (.leaf 10968637680))) (.node 11764977840 (.node 11693349360 (.leaf 11562030480) (.leaf 11717225520)) (.node 12105213120 (.leaf 11872420560) (.leaf 12138469200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10087677600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13734761040 (.node 12907054160 (.node 12454401960 (.node 12338005680 (.leaf 12221609400) .empty) (.leaf 12504286080)) (.node 13136151600 (.leaf 12950617680) (.leaf 13346773440))) (.node 13941687760 (.node 13786492720 (.leaf 13768017120) (.leaf 13938454530)) (.node 14200346160 (.leaf 14133834000) (.leaf 14227733520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15397565040 (.node 15095702160 (.node 14976321360 (.leaf 14952445200) (.leaf 15024073680)) (.node 15241065840 (.leaf 15131516400) (.leaf 15364308960))) (.node 15763381920 (.node 15597101520 (.leaf 15422507100) (.leaf 15713497800)) (.node 16209713520 (.leaf 16166150000) (.leaf 16395247440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14239144920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12163411260 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8302934640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18235417200 (.node 17459442000 (.node 17200783600 (.node 16993856880 (.leaf 16906559670) .empty) (.leaf 17392929840)) (.node 17498240760 (.leaf 17486829360) (.leaf 18211541040))) (.node 18500161680 (.node 18354798000 (.leaf 18283169520) (.leaf 18390612240)) (.node 18656660880 (.leaf 18623404800) (.leaf 18681602940))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19787367600 (.node 19388294640 (.node 19011392400 (.leaf 18972593640) (.leaf 19022477760)) (.node 19654343280 (.leaf 19425245840) (.leaf 19689349680))) (.node 20459879440 (.node 20165655510 (.leaf 19864965120) (.leaf 20252952720)) (.node 20652025680 (.leaf 20615074480) (.leaf 20718537840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18856197360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21940698780 (.node 21649708080 (.node 21542265360 (.node 21494513040 (.leaf 21054793760) .empty) (.leaf 21613893840)) (.node 21882500640 (.leaf 21759257520) (.leaf 21915756720))) (.node 22281573600 (.node 22231689480 (.leaf 22115293200) (.leaf 22270488240)) (.node 22647390480 (.leaf 22580878320) (.leaf 22684341680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23911121520 (.node 23124060960 (.node 22948445520 (.leaf 22913439120) (.leaf 23046463440)) (.node 23512048560 (.leaf 23424751350) (.leaf 23874170320))) (.node 24753608880 (.node 24016432440 (.leaf 23977633680) (.leaf 24313889600)) (.node 24872989680 (.leaf 24801361200) (.leaf 24908803920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22772589840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20757336600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25529584080 (.node 25174852560 (.node 25063998960 (.node 25025200200 (.leaf 25018353360) .empty) (.leaf 25141596480)) (.node 25374389040 (.leaf 25199794620) (.leaf 25490785320))) (.node 25943437520 (.node 25839974160 (.leaf 25540669440) (.leaf 25906486320)) (.node 26305559280 (.leaf 26031685680) (.leaf 26383156800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27572985440 (.node 27170217360 (.node 26771144400 (.leaf 26683847190) (.leaf 27133266160)) (.node 27275528280 (.leaf 27236729520) (.leaf 27547119600))) (.node 28060457040 (.node 27935107200 (.leaf 27876909060) (.leaf 28012704720)) (.node 28167899760 (.leaf 28132085520) (.leaf 28203714000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26428081680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29165582160 (.node 28788679920 (.node 28458890460 (.leaf 28400692320) (.leaf 28633484880)) (.node 29060271240 (.leaf 28799765280) (.leaf 29099070000))) (.node 29642252640 (.node 29290781520 (.leaf 29202533360) (.leaf 29564655120)) (.node 29942943030 (.leaf 29687177520) (.leaf 29952642720))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31136004900 (.node 30495825360 (.node 30392362000 (.leaf 30304113840) (.leaf 30429313200)) (.node 30795130080 (.leaf 30534624120) (.leaf 30806215440))) (.node 31426995600 (.node 31271800560 (.leaf 31194203040) (.leaf 31391181360)) (.node 63138515440 (.leaf 62931588720) (.leaf 63144981900))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30030240240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28323094800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24944618160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16605869280 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 64017954000 (.node 63689305680 (.node 63435972600 (.node 63380837520 (.leaf 63319576320) .empty) (.leaf 63552368880)) (.node 63733429760 (.leaf 63726963300) (.leaf 63751905360))) (.node 64328344080 (.node 64197025200 (.leaf 64173149040) (.leaf 64268653680)) (.node 64483539120 (.leaf 64340282160) (.leaf 64749587760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 66190684560 (.node 65414709360 (.node 65362977680 (.leaf 64949124240) (.leaf 65381453280)) (.node 65802696960 (.leaf 65747270160) (.leaf 66113087040))) (.node 66578672160 (.node 66404077740 (.leaf 66345879600) (.leaf 66552806320)) (.node 66811464720 (.leaf 66695068440) (.leaf 66860473680))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 64920025170 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 67587439920 (.node 67376818080 (.node 67011001200 (.node 66992525600 (.leaf 66986059140) .empty) (.leaf 67277049840)) (.node 67456121040 (.leaf 67432244880) (.leaf 67527749520))) (.node 68008683600 (.node 67742634960 (.leaf 67599378000) (.leaf 67961733840)) (.node 68208220080 (.leaf 68179121010) (.leaf 68622073520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 69663173580 (.node 69139390320 (.node 69006366000 (.leaf 68673805200) (.leaf 69061792800)) (.node 69449780400 (.leaf 69372182880) (.leaf 69604975440))) (.node 70070560560 (.node 69837768000 (.leaf 69811902160) (.leaf 69954164280)) (.node 70207497360 (.leaf 70119569520) (.leaf 70225755600))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 68640549120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 66948401520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 71220829680 (.node 70786845360 (.node 70635913920 (.node 70536145680 (.leaf 70270097040) .empty) (.leaf 70691340720)) (.node 70858473840 (.leaf 70846535760) (.leaf 71001730800))) (.node 71738907240 (.node 71438216850 (.leaf 71267779440) (.leaf 71467315920)) (.node 71932901040 (.leaf 71881169360) (.leaf 72265461840))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 73329656400 (.node 72922269420 (.node 72631278720 (.leaf 72398486160) (.leaf 72864071280)) (.node 73096863840 (.leaf 73070998000) (.leaf 73213260120))) (.node 73795241520 (.node 73529192880 (.leaf 73484851440) (.leaf 73599205680)) (.node 73950436560 (.leaf 73895009760) (.leaf 74045941200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 72320888640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 75140265200 (.node 74526875280 (.node 74260826640 (.node 74189198160 (.leaf 74117569680) .empty) (.leaf 74479925520)) (.node 74726411760 (.leaf 74697312690) (.leaf 74998003080))) (.node 75579984480 (.node 75493257840 (.leaf 75191996880) (.leaf 75524557680)) (.node 75890374560 (.leaf 75657582000) (.leaf 76123167120))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 76858301520 (.node 76472355960 (.node 76330093840 (.leaf 76239563400) (.leaf 76355959680)) (.node 76743947280 (.leaf 76522240080) (.leaf 76788288720))) (.node 77305037040 (.node 77154105600 (.leaf 77054337360) (.leaf 77209532400)) (.node 77376665520 (.leaf 77364727440) (.leaf 77448294000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 76181365260 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 74105631600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 70251621440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 78761482800 (.node 77985507600 (.node 77956408530 (.node 77785971120 (.leaf 77739021360) .empty) (.leaf 77959641760)) (.node 78399361040 (.leaf 78257098920) (.leaf 78752353680))) (.node 79382262960 (.node 78916677840 (.leaf 78783653520) (.leaf 79149470400)) (.node 79589189680 (.leaf 79440461100) (.leaf 79615055520))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 80623823280 (.node 80313433200 (.node 80003043120 (.leaf 79781335920) (.leaf 80047384560)) (.node 80413201440 (.leaf 80337937680) (.leaf 80468628240))) (.node 80924513670 (.node 80707389840 (.leaf 80635761360) (.leaf 80779018320)) (.node 81244603440 (.leaf 81218737600) (.leaf 81516194760))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 79731451800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 82874151360 (.node 82408566240 (.node 82042749360 (.node 82020578640 (.leaf 82011449520) .empty) (.leaf 82175773680)) (.node 82699556940 (.leaf 82641358800) (.leaf 82848285520))) (.node 83262138960 (.node 83024781840 (.leaf 82990547640) (.leaf 83040431760)) (.node 83597033520 (.leaf 83572529040) (.leaf 83672297280))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 84917552720 (.node 84183609510 (.node 83966485680 (.leaf 83894857200) (.leaf 84038114160)) (.node 84503699280 (.leaf 84477833440) (.leaf 84775290600))) (.node 85301845200 (.node 85270545360 (.leaf 85072747760) (.leaf 85279674480)) (.node 85667662080 (.leaf 85434869520) (.leaf 85900454640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 83882919120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 81658456880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87076669680 (.node 86299527600 (.node 86249643480 (.node 86133247200 (.leaf 86107381360) .empty) (.leaf 86283877680)) (.node 86831624880 (.leaf 86521234800) (.leaf 86931393120))) (.node 87297210000 (.node 87153953040 (.leaf 87142014960) (.leaf 87225581520)) (.node 87762795120 (.leaf 87442705350) (.leaf 88034386440))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89366477200 (.node 88926757920 (.node 88560941040 (.leaf 88538770320) (.leaf 88693965360)) (.node 89159550480 (.leaf 89043154200) (.leaf 89217748620))) (.node 90335765520 (.node 89542973520 (.leaf 89508739320) (.leaf 89558623440)) (.node 90484677360 (.leaf 90401110800) (.leaf 90556305840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 88331843600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 91953061200 (.node 91746134480 (.node 91293482280 (.leaf 91021890960) (.leaf 91590939440)) (.node 91820036880 (.leaf 91797866160) (.leaf 91894863060))) (.node 92551670640 (.node 92418646320 (.leaf 92185853760) (.leaf 92476844460)) (.node 92802069360 (.leaf 92625573040) (.leaf 92817719280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94552578120 (.node 93887030160 (.node 93743773200 (.leaf 93660206640) (.leaf 93815401680)) (.node 93970596720 (.leaf 93960897030) (.leaf 94280986800))) (.node 95079132720 (.node 95005230320 (.leaf 94813084080) (.leaf 95056962000)) (.node 95212157040 (.leaf 95153958900) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 93078225240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90701801190 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85958652780 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 77519922480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 63293710480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 7 27120333240) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 82990547640 =
      [0, 0, 11523231720, 17343045720, 26072766720, 26771144400, 31426995600, 38759961240, 42251849640, 43415812440, 47489682240, 49817607840, 52960307400, 54124270200, 55171836720, 56452195800, 83572529040, 83572529040, 107433766440, 120470149800, 121052131200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 7 82990547640 = 27120333240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 7 20 phases = true := by
  decide +kernel

theorem exactSample_55_7 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((27120333240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 7 (by decide) 27120333240 82990547640 phases ?_ phasesBound witnessGap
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
