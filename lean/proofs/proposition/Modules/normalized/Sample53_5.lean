import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 905304400 (.node 581981400 (.node 317444400 (.node 232792560 (.leaf 166280400) .empty) (.leaf 387987600)) (.node 698377680 (.leaf 646646000) (.leaf 831402000))) (.node 1522105200 (.node 1454953500 (.node 1396755360 (.leaf 1330243200) .empty) (.leaf 1496523600)) (.node 1551950400 (.leaf 1531530000) (.leaf 1701176400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2645370000 (.node 2222110800 (.node 2095133040 (.node 1985583600 (.leaf 1939938000) .empty) (.leaf 2182430250)) (.node 2494206000 (.leaf 2259457200) (.leaf 2560718160))) (.node 3159327600 (.node 2909907000 (.leaf 2715913200) (.leaf 2974571600)) (.node 3724680960 (.leaf 3233230000) (.leaf 3782879100))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1810608800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4510355850 (.node 4029102000 (.node 3859455600 (.node 3850030800 (.leaf 3824449200) .empty) (.leaf 3879876000)) (.node 4267863600 (.leaf 4138534400) (.leaf 4423058640))) (.node 4888643760 (.node 4587382800 (.leaf 4550036400) (.leaf 4822131600)) (.node 4988412000 (.leaf 4973295600) (.leaf 5043838800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6466460000 (.node 6130204080 (.node 6052606560 (.node 5487253200 (.leaf 5302497200) .empty) (.leaf 6110804700)) (.node 6207801600 (.leaf 6152374800) (.leaf 6357027600))) (.node 6877962000 (.node 6595789200 (.leaf 6536098800) (.leaf 6750984240)) (.node 7150057200 (.leaf 6915308400) (.leaf 7216569360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5237832600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3802278480 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8480300400 (.node 7815178800 (.node 7565758200 (.node 7371764400 (.leaf 7316337600) .empty) (.leaf 7630422800)) (.node 8380532160 (.leaf 8025217200) (.leaf 8458129680))) (.node 8864024400 (.node 8665056400 (.node 8613324720 (.leaf 8535727200) .empty) (.leaf 8684953200)) (.node 9020711700 (.leaf 8923714800) (.leaf 9078909840))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9958348400 (.node 9629146800 (.node 9517107600 (.node 9477982800 (.leaf 9243234000) .empty) (.leaf 9544494960)) (.node 9699690000 (.leaf 9644263200) (.leaf 9893683800))) (.node 10708457760 (.node 10353142800 (.leaf 10143104400) (.leaf 10621160550)) (.node 10808226000 (.leaf 10786055280) (.leaf 10863652800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9205887600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11845033200 (.node 11251640400 (.node 11110554000 (.node 11012878800 (.leaf 10992982000) .empty) (.leaf 11191950000)) (.node 11406835440 (.leaf 11348637300) (.leaf 11533813200))) (.node 12221609400 (.node 11972188800 (.leaf 11872420560) (.leaf 12027615600)) (.node 12949086150 (.leaf 12286274000) (.leaf 13036383360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13676562900 (.node 13340804400 (.node 13269175920 (.node 13191578400 (.leaf 13136151600) .empty) (.leaf 13320907600)) (.node 13519875600 (.leaf 13438479600) (.leaf 13579566000))) (.node 14172958800 (.node 13801273200 (.leaf 13734761040) (.leaf 13861738800)) (.node 14300114400 (.leaf 14200346160) (.leaf 14355541200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13113980880 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10941250320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7301221200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15597101520 (.node 15277011750 (.node 14549535000 (.node 14518904400 (.leaf 14466394800) .empty) (.leaf 14614199600)) (.node 15464077200 (.leaf 15441906480) (.leaf 15519504000))) (.node 16062686640 (.node 16004488500 (.node 15847801200 (.leaf 15766405200) .empty) (.leaf 16026872400)) (.node 16189664400 (.leaf 16129198800) (.leaf 16500884400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17459442000 (.node 16794320400 (.node 16761064320 (.node 16683466800 (.leaf 16628040000) .empty) (.leaf 16774758000)) (.node 16877460600 (.leaf 16846830000) (.leaf 16942125200))) (.node 17925027120 (.node 17792002800 (.leaf 17604937350) (.leaf 17847429600)) (.node 18175726800 (.leaf 18094330800) (.leaf 18332414100))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16528271760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19088989920 (.node 18817398600 (.node 18517590000 (.node 18457124400 (.leaf 18390612240) .empty) (.leaf 18752734000)) (.node 18955965600 (.leaf 18856197360) (.leaf 19011392400))) (.node 19787367600 (.node 19122246000 (.leaf 19102683600) (.leaf 19205386200)) (.node 19932862950 (.leaf 19903763880) (.leaf 20119928400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21012591600 (.node 20682723600 (.node 20503652400 (.node 20422256400 (.leaf 20252952720) .empty) (.leaf 20660339700)) (.node 20785050000 (.leaf 20718537840) (.leaf 20845515600))) (.node 21416915520 (.node 21145324200 (.leaf 21080659600) (.leaf 21339318000)) (.node 21450171600 (.leaf 21430609200) (.leaf 21533311800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20175355200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18354798000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22988265300 (.node 22580878320 (.node 22447854000 (.node 22373951600 (.leaf 22326922800) .empty) (.leaf 22503280800)) (.node 22750182000 (.leaf 22614134400) (.leaf 22831578000))) (.node 23340517200 (.node 23046463440 (.leaf 23010649200) (.leaf 23112975600)) (.node 23473249800 (.leaf 23408585200) (.leaf 23667243600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24831206400 (.node 24443218800 (.node 23861237400 (.node 23778097200 (.leaf 23758534800) .empty) (.leaf 24032408400)) (.node 24701877200 (.leaf 24654848400) (.leaf 24775779600))) (.node 25316190900 (.node 24942060000 (.leaf 24908803920) (.leaf 25078107600)) (.node 25374389040 (.leaf 25338574800) (.leaf 25440901200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23744841120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26771144400 (.node 26072766720 (.node 25995169200 (.node 25801175400 (.leaf 25736510800) .empty) (.leaf 26043667650)) (.node 26189163000 (.leaf 26106022800) (.leaf 26360334000))) (.node 27159132000 (.node 27029802800 (.leaf 26982774000) (.leaf 27103705200)) (.node 27269985600 (.leaf 27236729520) (.leaf 27406033200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28400692320 (.node 28064436400 (.node 27768826800 (.node 27666500400 (.leaf 27644116500) .empty) (.leaf 27845571600)) (.node 28323094800 (.leaf 28129101000) (.leaf 28371593250))) (.node 29099070000 (.node 28478289840 (.leaf 28433948400) (.leaf 28688259600)) (.node 29310699600 (.leaf 29228399200) (.leaf 29487057600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27506278800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25517646000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22115293200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14433138720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30651020400 (.node 29994426000 (.node 29834204400 (.node 29733958800 (.leaf 29597911200) .empty) (.leaf 29972042100)) (.node 30392362000 (.leaf 30173497200) (.leaf 30457026600))) (.node 31016185200 (.node 30761874000 (.node 30728617920 (.leaf 30699518850) .empty) (.leaf 30806215440)) (.node 31426995600 (.leaf 31290058800) (.leaf 31556324800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32461629200 (.node 32092117200 (.node 31925836800 (.node 31892580720 (.leaf 31814983200) .empty) (.leaf 32061884400)) (.node 32299967700 (.leaf 32241769560) (.leaf 32322351600))) (.node 32978946000 (.node 32720287600 (.leaf 32501422800) (.leaf 32784952200)) (.node 33056543520 (.leaf 33027444450) (.leaf 33089799600))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31638625200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 34220506320 (.node 33884250400 (.node 33617984400 (.node 33543291600 (.leaf 33289336080) .empty) (.leaf 33754921200)) (.node 33999966000 (.leaf 33966550800) (.leaf 34142908800))) (.node 34789554800 (.node 34420042800 (.leaf 34253762400) (.leaf 34627893300)) (.node 35008419600 (.leaf 34829348400) (.leaf 35048213200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 36082846800 (.node 35462066640 (.node 35384469120 (.node 35355370050 (.leaf 35306871600) .empty) (.leaf 35417725200)) (.node 35871217200 (.leaf 35617261680) (.leaf 35945910000))) (.node 36581688000 (.node 36327891600 (.leaf 36294476400) (.leaf 36548431920)) (.node 36747968400 (.leaf 36703626960) (.leaf 36955818900))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35112877800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33134141040 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 37945187280 (.node 37634797200 (.node 37376138800 (.node 37336345200 (.leaf 37157274000) .empty) (.leaf 37440803400)) (.node 37745650800 (.leaf 37712394720) (.leaf 37789992240))) (.node 76967040150 (.node 38410772400 (.node 38273835600 (.leaf 38199142800) .empty) (.leaf 76927359600)) (.node 77209532400 (.leaf 77163886800) (.leaf 77448294000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 78408766800 (.node 77830312560 (.node 77752715040 (.node 77694516900 (.leaf 77652946800) .empty) (.leaf 77819227200)) (.node 78244166000 (.leaf 77985507600) (.leaf 78318068400))) (.node 78761482800 (.node 78502824400 (.leaf 78451092720) (.leaf 78567489000)) (.node 78916677840 (.leaf 78832026000) (.leaf 78983190000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 77627365200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 80080640640 (.node 79776219600 (.node 79491812400 (.node 79455776400 (.leaf 79294965750) .empty) (.leaf 79537458000)) (.node 79980872400 (.leaf 79955290800) (.leaf 80022442500))) (.node 80507427000 (.node 80158238160 (.leaf 80147152800) (.leaf 80313433200)) (.node 80645994000 (.leaf 80572091600) (.leaf 80736692400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 81783702000 (.node 81311115600 (.node 81159951600 (.node 80895414600 (.leaf 80830750000) .empty) (.leaf 81244603440)) (.node 81593792280 (.leaf 81477396000) (.leaf 81622891350))) (.node 82283216400 (.node 81865383600 (.leaf 81819738000) (.leaf 82093611600)) (.node 82408566240 (.leaf 82350368100) (.leaf 82462287600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 80779018320 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 79149470400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 37117480400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 83487877200 (.node 83064618000 (.node 82835352600 (.node 82641358800 (.leaf 82486163760) .empty) (.leaf 82900017200)) (.node 83158675600 (.leaf 83106943920) (.leaf 83223340200))) (.node 84193309200 (.node 83805321600 (.node 83639041200 (.leaf 83572529040) .empty) (.leaf 84063980000)) (.node 84421537200 (.leaf 84304162800) (.leaf 84611142000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 85434869520 (.node 84969284400 (.node 84803004000 (.node 84790213200 (.leaf 84736491840) .empty) (.leaf 84814089360)) (.node 85227942800 (.leaf 85163278200) (.leaf 85392543600))) (.node 85900454640 (.node 85551265800 (.leaf 85486601200) (.leaf 85815802800)) (.node 85966966800 (.leaf 85949463600) (.leaf 86055649680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 84678293700 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 87130929600 (.node 86939067600 (.node 86632088400 (.node 86521234800 (.leaf 86391905600) .empty) (.leaf 86749462800)) (.node 87064417440 (.leaf 87006219300) (.leaf 87118138800))) (.node 87555868400 (.node 87297210000 (.leaf 87142014960) (.leaf 87491203800)) (.node 87733696050 (.leaf 87720469200) (.leaf 87762795120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 88960014000 (.node 88383575280 (.node 88277389200 (.node 88228380240 (.leaf 88143728400) .empty) (.leaf 88294892400)) (.node 88719831200 (.leaf 88461172800) (.leaf 88849160400))) (.node 89351262000 (.node 89266993200 (.leaf 89077388400) (.leaf 89334144900)) (.node 89458855200 (.leaf 89446064400) (.leaf 89469940560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 87879191400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 86133247200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 90789098400 (.node 90090720720 (.node 90048394800 (.node 89883794000 (.leaf 89819129400) .empty) (.leaf 90061621650)) (.node 90622818000 (.leaf 90556305840) (.leaf 90711500880))) (.node 91662070500 (.node 91177086000 (.leaf 90918427600) (.leaf 91287939600)) (.node 91773990000 (.leaf 91679187600) (.leaf 91953061200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93117024000 (.node 92443150800 (.node 92389547250 (.node 92376320400 (.leaf 92211719600) .empty) (.leaf 92418646320)) (.node 92950743600 (.leaf 92884231440) (.leaf 93039426480))) (.node 93931797960 (.node 93505011600 (.leaf 93246353200) (.leaf 93615865200)) (.node 94007113200 (.leaf 93989996100) (.leaf 94101915600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92147055000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 95444949600 (.node 94746571920 (.node 94704246000 (.node 94539645200 (.leaf 94474980600) .empty) (.leaf 94717472850)) (.node 95278669200 (.leaf 94771076400) (.leaf 95367352080))) (.node 96317921700 (.node 95832937200 (.leaf 95574278800) (.leaf 95943790800)) (.node 96429841200 (.leaf 96335038800) (.leaf 96608912400))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 98645847300 (.node 97606594800 (.node 97045398450 (.node 97032171600 (.leaf 96867570800) .empty) (.leaf 97074497520)) (.node 97772875200 (.leaf 97695277680) (.leaf 98271716400))) (.node 99195496400 (.node 98936838000 (.leaf 98757766800) (.leaf 99130831800)) (.node 99402423120 (.leaf 99360097200) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 96802906200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 94280986800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 89625135600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 82475078400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 29564655120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 5 26291865600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31290058800 =
      [0, 8490081600, 9037828800, 13419806400, 17117100000, 19034215200, 19034215200, 45326080800, 46695448800, 56144088000, 61210749600, 64223359200, 65044980000, 73808935200, 74082808800, 90926035200, 94075581600, 95718823200, 102976473600, 117628711200, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 5 31290058800 = 26291865600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 5 20 phases = true := by
  decide +kernel

theorem exactSample_53_5 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((26291865600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 5 (by decide) 26291865600 31290058800 phases ?_ phasesBound witnessGap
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
