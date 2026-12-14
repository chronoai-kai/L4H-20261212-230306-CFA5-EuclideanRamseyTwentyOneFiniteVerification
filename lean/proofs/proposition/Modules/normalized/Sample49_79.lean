import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 982901920 (.node 640179540 (.node 426786360 (.node 387987600 (.leaf 232792560) .empty) (.leaf 491450960)) (.node 853572720 (.leaf 698377680) (.leaf 931170240))) (.node 1474352880 (.node 1206288720 (.leaf 1163962800) (.leaf 1454953500)) (.node 1629547920 (.leaf 1557919440) (.leaf 1668346680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2327925600 (.node 2095133040 (.leaf 1775043270) (.leaf 2179784880)) (.node 2715913200 (.leaf 2560718160) (.leaf 2725042320))) (.node 2974571600 (.node 2909907000 (.leaf 2871108240) (.leaf 2971528560)) (.node 3153281040 (.leaf 3026303280) (.leaf 3241188720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1733011280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4126777200 (.node 3957473520 (.node 3599331120 (.leaf 3491888400) (.leaf 3724680960)) (.node 4044770730 (.leaf 4030986960) (.leaf 4112668560))) (.node 4423058640 (.node 4216131920 (.leaf 4151467320) (.leaf 4364860500)) (.node 4836912080 (.leaf 4790625840) (.leaf 4888643760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5509423920 (.node 5282600400 (.node 5100273360 (.leaf 4966241280) (.leaf 5179634460)) (.node 5393027640 (.leaf 5354228880) (.leaf 5457692240))) (.node 6203237040 (.node 6052606560 (.leaf 5904465840) (.leaf 6078472400)) (.node 6449723280 (.leaf 6207801600) (.leaf 6607727280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4924458000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3259095840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7769451690 (.node 6983776800 (.node 6877962000 (.node 6750984240 (.leaf 6699252560) .empty) (.leaf 6965869680)) (.node 7320032720 (.leaf 7216569360) (.leaf 7449361920))) (.node 7992544560 (.node 7876148280 (.leaf 7851458160) (.leaf 7940812880)) (.node 8613324720 (.leaf 8147739600) (.leaf 8649138960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9681431760 (.node 9182373200 (.node 8904315420 (.leaf 8824954320) (.leaf 9078909840)) (.node 9434945520 (.leaf 9234104880) (.leaf 9544494960))) (.node 9932482560 (.node 9777287520 (.leaf 9719089380) (.leaf 9798450480)) (.node 10034584560 (.leaf 10010080080) (.leaf 10039179150))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8690922240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11406835440 (.node 10708457760 (.node 10423933520 (.leaf 10359268920) (.leaf 10475665200)) (.node 10941250320 (.leaf 10794223440) (.leaf 11174042880))) (.node 11872420560 (.node 11665493840 (.leaf 11576139120) (.leaf 11717225520)) (.node 11988816840 (.leaf 11924152240) (.leaf 12015677520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12913140240 (.node 12549635280 (.node 12373819920 (.leaf 12338005680) (.leaf 12415603200)) (.node 12803590800 (.leaf 12628996380) (.leaf 12907054160))) (.node 13269175920 (.node 13159626480 (.leaf 13113980880) (.leaf 13165712560)) (.node 13523131440 (.leaf 13443770340) (.leaf 13657163520))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12308906610 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10332408240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6634587960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15131516400 (.node 14355541200 (.node 14200346160 (.node 14057089200 (.leaf 13734761040) .empty) (.leaf 14316742440)) (.node 14496627600 (.leaf 14407272880) (.leaf 14898723840))) (.node 15597101520 (.node 15382216080 (.leaf 15364308960) (.leaf 15470123760)) (.node 15713497800 (.leaf 15648833200) (.leaf 15740358480))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16797821040 (.node 16274316240 (.node 16140284160 (.leaf 16038182160) (.leaf 16144848720)) (.node 16391334960 (.leaf 16295479200) (.leaf 16528271760))) (.node 16993856880 (.node 16890393520 (.leaf 16838661840) (.leaf 16955058120)) (.node 17247812400 (.leaf 17168451300) (.leaf 17381844480))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16033587570 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18303315030 (.node 18080222160 (.node 17511173680 (.leaf 17459442000) (.leaf 17925027120)) (.node 18196618440 (.leaf 18131953840) (.leaf 18221308560))) (.node 19088989920 (.node 18752734000 (.leaf 18623404800) (.leaf 18856197360)) (.node 19194804720 (.leaf 19106897040) (.leaf 19321782480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20168300880 (.node 19864965120 (.node 19554575040 (.leaf 19438178760) (.leaf 19623043440)) (.node 19994294320 (.leaf 19869529680) (.leaf 20020160160))) (.node 20718537840 (.node 20615074480 (.leaf 20252952720) (.leaf 20679739080)) (.node 20873732880 (.leaf 20790166320) (.leaf 20893132260))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19373514160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17423627760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21945989520 (.node 21649708080 (.node 21184122960 (.leaf 21148308720) (.leaf 21416915520)) (.node 21856634800 (.leaf 21707906220) (.leaf 21921299400))) (.node 22115293200 (.node 22027995990 (.leaf 21960098160) (.leaf 22041779760)) (.node 22473435600 (.leaf 22348085760) (.leaf 22580878320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23162859720 (.node 22919485680 (.node 22831578000 (.leaf 22801418640) (.leaf 22854751920)) (.node 23098195120 (.leaf 23046463440) (.leaf 23101238160))) (.node 23512048560 (.node 23279256000 (.leaf 23201658480) (.leaf 23356853520)) (.node 23848304480 (.leaf 23744841120) (.leaf 23892981840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22736073360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24617813220 (.node 24404420040 (.node 24297723450 (.leaf 24156704880) (.leaf 24339755440)) (.node 24514847280 (.leaf 24443218800) (.leaf 24598413840))) (.node 25141596480 (.node 24908803920 (.leaf 24866478000) (.leaf 25089864800)) (.node 25374389040 (.leaf 25219194000) (.leaf 25432587180))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 26332946640 (.node 25839974160 (.node 25684779120 (.leaf 25645980360) (.leaf 25723577880)) (.node 26305559280 (.leaf 26198116560) (.leaf 26331425120))) (.node 26644166640 (.node 26567450910 (.leaf 26460754320) (.leaf 26579432880)) (.node 26926339440 (.leaf 26887540680) (.leaf 27003936960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 25581315760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23977633680 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21106525440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13698946800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28591158960 (.node 27881385840 (.node 27617662800 (.node 27469522080 (.leaf 27236729520) .empty) (.leaf 27702314640)) (.node 28167899760 (.leaf 28045377360) (.leaf 28323094800))) (.node 28943874960 (.node 28805016240 (.leaf 28633484880) (.leaf 28866277440)) (.node 29157268140 (.leaf 29099070000) (.leaf 29564655120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30612221640 (.node 30185435280 (.node 29972042100 (.leaf 29922797520) (.leaf 30030240240)) (.node 30292131870 (.leaf 30263032800) (.leaf 30538151280))) (.node 31247924400 (.node 30961410480 (.leaf 30806215440) (.leaf 31194203040)) (.node 62979341040 (.leaf 31426995600) (.leaf 63086783760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 29811141360 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 63707563920 (.node 63425391120 (.node 63241978800 (.leaf 63114171120) (.leaf 63360657360)) (.node 63604100560 (.leaf 63552368880) (.leaf 63668765160))) (.node 64066962960 (.node 63862758960 (.leaf 63785161440) (.leaf 64017954000)) (.node 64354209920 (.leaf 64250746560) (.leaf 64398887280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 65372383440 (.node 64910325480 (.node 64803628890 (.leaf 64662610320) (.leaf 64826601840)) (.node 65020752720 (.leaf 64949124240) (.leaf 65104319280))) (.node 65880294480 (.node 65647501920 (.leaf 65414709360) (.leaf 65725099440)) (.node 66345879600 (.leaf 65938492620) (.leaf 66592365840))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64483539120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 63112649600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 67587439920 (.node 67044257280 (.node 66838852080 (.node 66811464720 (.leaf 66753266580) .empty) (.leaf 66966659760)) (.node 67319375760 (.leaf 67073356350) (.leaf 67393446120))) (.node 68123568240 (.node 67975427520 (.leaf 67742634960) (.leaf 68029148880)) (.node 68387291280 (.leaf 68208220080) (.leaf 68441012640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 69663173580 (.node 69343083810 (.node 69022994040 (.leaf 68829000240) (.leaf 69097064400)) (.node 69449780400 (.leaf 69372182880) (.leaf 69604975440))) (.node 70536145680 (.node 70070560560 (.leaf 69824074320) (.leaf 70477947540)) (.node 70768938240 (.leaf 70691340720) (.leaf 70830199440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 68673805200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72398486160 (.node 71753829840 (.node 71350919640 (.leaf 71312120880) (.leaf 71467315920)) (.node 72017552880 (.leaf 71932901040) (.leaf 72165693600))) (.node 73174461360 (.node 72747675000 (.leaf 72553681200) (.leaf 73067764770)) (.node 73329656400 (.leaf 73302269040) (.leaf 73437099120))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74545350880 (.node 74202628500 (.node 73950436560 (.leaf 73795241520) (.leaf 73989235320)) (.node 74416021680 (.leaf 74260826640) (.leaf 74493619200))) (.node 75120368400 (.node 74768737680 (.leaf 74726411760) (.leaf 75036801840)) (.node 75230795640 (.leaf 75191996880) (.leaf 75295460240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73548755280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71044056720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 66704022000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76355959680 (.node 75890374560 (.node 75742233840 (.node 75657582000 (.leaf 75478510800) .empty) (.leaf 75786911200)) (.node 76123167120 (.leaf 76074158160) (.leaf 76278362160))) (.node 76537020560 (.node 76472355960 (.leaf 76433557200) (.leaf 76533977520)) (.node 76715730000 (.leaf 76588752240) (.leaf 76780463760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 77675117520 (.node 77054337360 (.node 76899142320 (.leaf 76833797040) (.leaf 77028471520)) (.node 77287129920 (.leaf 77161780080) (.leaf 77519922480))) (.node 77927309460 (.node 77713916280 (.leaf 77689226160) (.leaf 77778580880)) (.node 78140702640 (.leaf 77985507600) (.leaf 78218300160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 76803637680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 79062173190 (.node 78845049360 (.node 78742083420 (.leaf 78493418640) (.leaf 78761482800)) (.node 78955476600 (.leaf 78916677840) (.leaf 79020141200))) (.node 79770250560 (.node 79466914800 (.leaf 79382262960) (.leaf 79615055520)) (.node 80012172240 (.leaf 80003043120) (.leaf 80080640640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80779018320 (.node 80313433200 (.node 80258658480 (.leaf 80197036920) (.leaf 80261701520)) (.node 80528318640 (.leaf 80440410960) (.leaf 80546225760))) (.node 81331900650 (.node 81011810880 (.leaf 80882481680) (.leaf 81244603440)) (.node 81438597240 (.leaf 81413907120) (.leaf 81503261840))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 80158238160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 78451092720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82387403280 (.node 82124042000 (.node 81710188560 (.leaf 81651990420) (.leaf 82077755760)) (.node 82211587920 (.leaf 82175773680) (.leaf 82253371200))) (.node 82680157560 (.node 82569730320 (.leaf 82466764380) (.leaf 82641358800)) (.node 82757755080 (.leaf 82744822160) (.leaf 82796553840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 83894857200 (.node 83365602320 (.node 83243880720 (.leaf 83106943920) (.leaf 83339736480)) (.node 83494931520 (.leaf 83490366960) (.leaf 83601628110))) (.node 84165091920 (.node 83986382480 (.leaf 83921717880) (.leaf 84038114160)) (.node 84270906720 (.leaf 84252999600) (.leaf 84503699280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 82837394640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 85978052160 (.node 85434869520 (.node 85227942800 (.leaf 85138588080) (.leaf 85279674480)) (.node 85900454640 (.leaf 85578126480) (.leaf 85936268880))) (.node 86469503120 (.node 86191445340 (.leaf 86112084240) (.leaf 86366039760)) (.node 86722075440 (.leaf 86521234800) (.leaf 86831624880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 87646398840 (.node 87219612480 (.node 87064417440 (.leaf 87006219300) (.leaf 87085580400)) (.node 87326309070 (.leaf 87297210000) (.leaf 87619538160))) (.node 88059076560 (.node 87762795120 (.leaf 87711063440) (.leaf 87969721840)) (.node 88228380240 (.leaf 88081353360) (.leaf 88461172800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 86968561680 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 84736491840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81554993520 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75337492230 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 27081534480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 79 25141596480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (79 * (maximumGapScale / 10) : ℕ) 30030240240 =
      [0, 2793510720, 27935107200, 27935107200, 29331862560, 37712394720, 41902660800, 58663725120, 65181916800, 65647501920, 65647501920, 67975427520, 70303353120, 71234523360, 74493619200, 81477396000, 86598832320, 88461172800, 90789098400, 94513779360, 106153407360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 79 30030240240 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 79 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 79 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 79 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 79 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 79 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 79 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 79 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 79 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 79 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 79 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 79 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 79 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 79 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 79 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 79 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 79 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 79 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 79 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 79 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 79 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 79 20 phases = true := by
  decide +kernel

theorem exactSample_49_79 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((79 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 79 (by decide) 25141596480 30030240240 phases ?_ phasesBound witnessGap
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
