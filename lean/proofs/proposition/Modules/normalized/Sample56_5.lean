import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 984891600 (.node 465585120 (.node 268606800 (.leaf 0) (.leaf 387987600)) (.node 890089200 (.leaf 775975200) .empty)) (.node 1629547920 (.node 1396755360 (.leaf 1163962800) (.leaf 1587222000)) (.node 1798851600 (.leaf 1681279600) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3218014800 (.node 2793510720 (.node 2596532400 (.leaf 2327925600) (.leaf 2715913200)) (.node 3103900800 (.leaf 3001798800) .empty)) (.node 3491888400 (.node 3362559200 (.leaf 3312817200) .empty) (.node 3902698800 (.leaf 3879876000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2198596400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4924458000 (.node 4190266080 (.node 4009205200 (.leaf 3957473520) (.leaf 4126777200)) (.node 4655851200 (.leaf 4526522000) .empty)) (.node 5431826400 (.node 5121436320 (.leaf 5043838800) (.leaf 5329724400)) (.node 5664618960 (.leaf 5640742800) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6518191680 (.node 6243073200 (.node 6207801600 (.leaf 5819814000) (.leaf 6230624400)) (.node 6454702800 (.leaf 6285399120) .empty)) (.node 7371764400 (.node 6983776800 (.leaf 6854447600) .empty) (.node 7759752000 (.leaf 7449361920) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5690484800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3915147600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8613324720 (.node 8535727200 (.node 8018410400 (.leaf 7992544560) (.leaf 8147739600)) (.node 8570998800 (.leaf 8558550000) .empty)) (.node 9182373200 (.node 8782628400 (.leaf 8684953200) (.leaf 8846117280)) (.node 9699690000 (.leaf 9311702400) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10863652800 (.node 10320470160 (.node 10087677600 (.leaf 9863053200) (.leaf 10296594000)) (.node 10604994400 (.leaf 10475665200) .empty)) (.node 10941250320 (.node 10898924400 (.leaf 10886475600) .empty) (.node 11110554000 (.leaf 11012878800) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9777287520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12190978800 (.node 11639628000 (.node 11510298800 (.leaf 11406835440) (.leaf 11571159600)) (.node 12105213120 (.leaf 12027615600) .empty)) (.node 12803590800 (.node 12624519600 (.leaf 12415603200) (.leaf 12648395760)) (.node 13191578400 (.leaf 12932920000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13899085200 (.node 13650109200 (.node 13438479600 (.leaf 13340804400) (.leaf 13501968480)) (.node 13838224400 (.leaf 13734761040) .empty)) (.node 14433138720 (.node 14355541200 (.leaf 13967553600) .empty) (.node 14952445200 (.leaf 14743528800) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13269175920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11174042880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7968668400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15829894080 (.node 15597101520 (.node 15260845600 (.leaf 15131516400) (.leaf 15519504000)) (.node 15766405200 (.leaf 15668730000) .empty)) (.node 16227010800 (.node 16062686640 (.leaf 15978034800) (.leaf 16166150000)) (.node 16683466800 (.leaf 16295479200) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18094330800 (.node 17847429600 (.node 17304246960 (.leaf 17226649440) (.leaf 17459442000)) (.node 17996655600 (.leaf 17925027120) .empty)) (.node 18390612240 (.node 18305960400 (.leaf 18157819680) .empty) (.node 18554936400 (.leaf 18494075600) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16724307600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20175355200 (.node 19239620400 (.node 19011392400 (.leaf 18712940400) (.leaf 19052233200)) (.node 19787367600 (.leaf 19554575040) .empty)) (.node 20485745280 (.node 20324581200 (.leaf 20252952720) (.leaf 20422256400)) (.node 20718537840 (.leaf 20633886000) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22115293200 (.node 21727305600 (.node 21339318000 (.leaf 21040866000) (.leaf 21567546000)) (.node 21882500640 (.leaf 21856634800) .empty)) (.node 22652506800 (.node 22503280800 (.leaf 22348085760) .empty) (.node 22813670880 (.leaf 22750182000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20951330400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18623404800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24055231200 (.node 23585562000 (.node 23279256000 (.leaf 23046463440) (.leaf 23368791600)) (.node 23895471600 (.leaf 23667243600) .empty)) (.node 24831206400 (.node 24210426240 (.leaf 24184560400) (.leaf 24443218800)) (.node 25089864800 (.leaf 24980432400) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 25995169200 (.node 25607181600 (.node 25374389040 (.leaf 25289737200) (.leaf 25501366800)) (.node 25913487600 (.leaf 25696717200) .empty)) (.node 26512486000 (.node 26383156800 (.leaf 26223397200) .empty) (.node 26771144400 (.leaf 26538351840) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25141596480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27935107200 (.node 27617662800 (.node 27417790400 (.leaf 27159132000) (.leaf 27469522080)) (.node 27829292400 (.leaf 27702314640) .empty)) (.node 28711082400 (.node 28323094800 (.leaf 28024642800) .empty) (.node 28840411600 (.leaf 28740927600) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30157218000 (.node 29745716000 (.node 29236006800 (.leaf 29099070000) (.leaf 29487057600)) (.node 30030240240 (.leaf 29945588400) .empty)) (.node 30446816400 (.node 30352568400 (.leaf 30263032800) .empty) (.node 31039008000 (.leaf 30651020400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28866277440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 26908081200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22961811600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14976321360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32273514000 (.node 31563932400 (.node 31194203040 (.leaf 31168337200) (.leaf 31426995600)) (.node 31814983200 (.leaf 31737385680) .empty)) (.node 32590958400 (.node 32358165840 (.leaf 32332300000) (.leaf 32485143600)) (.node 32774742000 (.leaf 32680494000) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 34065311280 (.node 33522128640 (.node 33396778800 (.leaf 33366933600) (.leaf 33496262800)) (.node 33891858000 (.leaf 33754921200) .empty)) (.node 34601439600 (.node 34576542000 (.leaf 34142908800) .empty) (.node 34686091440 (.leaf 34660225600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 32978946000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 35824188400 (.node 35384469120 (.node 35008419600 (.leaf 34918884000) (.leaf 35306871600)) (.node 35724704400 (.leaf 35694859200) .empty)) (.node 36393236880 (.node 36082846800 (.leaf 35850054240) (.leaf 36341505200)) (.node 36904467600 (.leaf 36470834400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 37634797200 (.node 37308070800 (.node 37140994800 (.leaf 37014017040) (.leaf 37246809600)) (.node 37479602160 (.leaf 37352624400) .empty)) (.node 38152114000 (.node 38052630000 (.leaf 38022784800) .empty) (.node 38410772400 (.leaf 38177979840) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 36988151200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 34813069200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39635996400 (.node 39341942640 (.node 38768914800 (.leaf 38721162480) (.leaf 39232393200)) (.node 39574735200 (.leaf 39468920400) .empty)) (.node 40350710400 (.node 39807527760 (.leaf 39680550000) (.leaf 39962722800)) (.node 40428307920 (.leaf 40380555600) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 41669868240 (.node 41049088080 (.node 40738698000 (.leaf 40505905440) (.leaf 40997356400)) (.node 41560318800 (.leaf 41096840400) .empty)) (.node 83882919120 (.node 41902660800 (.leaf 41796846000) .empty) (.node 84451967600 (.leaf 83934650800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 40480039600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 85336851600 (.node 84969284400 (.node 84736491840 (.leaf 84546025200) (.leaf 84757654800)) (.node 85243158000 (.leaf 85148355600) .empty)) (.node 86133247200 (.node 85667662080 (.leaf 85357272000) (.leaf 85864640400)) (.node 86262576400 (.leaf 86210844720) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 87530002560 (.node 87064417440 (.node 86873950800 (.leaf 86831624880) (.leaf 86909222400)) (.node 87297210000 (.leaf 87085580400) .empty)) (.node 87685197600 (.node 87664777200 (.leaf 87571083600) .empty) (.node 88192566000 (.leaf 87995587680) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 86779893200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 84503699280 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 38669430800 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 89201876400 (.node 88908850800 (.node 88538770320 (.leaf 88461172800) (.leaf 88590502000)) (.node 89159550480 (.leaf 89107818800) .empty)) (.node 89625135600 (.node 89392343040 (.leaf 89237148000) (.leaf 89413506000)) (.node 90271781600 (.leaf 90013123200) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 91435744400 (.node 90866695920 (.node 90583693200 (.leaf 90520491600) (.leaf 90789098400)) (.node 91236776400 (.leaf 90918427600) .empty)) (.node 91565073600 (.node 91529802000 (.leaf 91487476080) .empty) (.node 91741431600 (.leaf 91720268640) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 90323513280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 92911618800 (.node 92599707200 (.node 92341048800 (.leaf 92198106000) (.leaf 92573841360)) (.node 92848417200 (.leaf 92651438880) .empty)) (.node 93763670000 (.node 93194621520 (.leaf 93117024000) (.leaf 93564702000)) (.node 93857727600 (.leaf 93815401680) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 94927632800 (.node 94526031600 (.node 94069357200 (.leaf 94048194240) (.leaf 94280986800)) (.node 94901766960 (.leaf 94668974400) .empty)) (.node 95444949600 (.node 95239544400 (.leaf 95176342800) .empty) (.node 95892627600 (.leaf 95522547120) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 93892999200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 91953061200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 96996900000 (.node 96376119840 (.node 96143327280 (.leaf 96091595600) (.leaf 96220924800)) (.node 96608912400 (.leaf 96397282800) .empty)) (.node 98220553200 (.node 97514216800 (.leaf 97229692560) (.leaf 97772875200)) (.node 98419521200 (.leaf 98252154000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 99557618160 (.node 98936838000 (.node 98704045440 (.leaf 98548850400) (.leaf 98725208400)) (.node 99324825600 (.leaf 99059360400) .empty)) (.node 100548478800 (.node 100100800800 (.leaf 99842142400) .empty) (.node 100580079600 (.leaf 100566385920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 98471252880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 101885543760 (.node 101264763600 (.node 101031971040 (.leaf 100876776000) (.leaf 101053134000)) (.node 101652751200 (.leaf 101387286000) .empty)) (.node 102876404400 (.node 102428726400 (.leaf 102170068000) .empty) (.node 103075372400 (.leaf 102908005200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 105403298000 (.node 104213469360 (.node 103381059600 (.leaf 103359896640) (.leaf 103592689200)) (.node 105204330000 (.leaf 104756652000) .empty)) (.node 105708985200 (.node 105687822240 (.leaf 105532627200) .empty) (.node 107084577600 (.leaf 105920614800) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 103204701600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 100747446800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 95924228400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 88255767600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31068853200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 56 5 24443218800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 8147739600, 8147739600, 32590958400, 37246809600, 37246809600, 45394549200, 55870214400, 64017954000, 69837768000, 73329656400, 74493619200, 82641358800, 88461172800, 88461172800, 107084577600, 110576466000, 110576466000, 129199870800, 129199870800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 5 18623404800 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 56 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 56 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 56 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 56 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 56 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 56 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 56 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 56 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 56 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 56 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 56 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 56 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 56 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 56 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 56 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 56 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 56 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 56 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 56 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 56 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 56 5 20 phases = true := by
  decide +kernel

theorem exactSample_56_5 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 56 5 (by decide) 24443218800 18623404800 phases ?_ phasesBound witnessGap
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
