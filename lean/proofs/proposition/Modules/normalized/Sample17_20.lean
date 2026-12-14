import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 290990700 (.node 179071200 (.node 122522400 (.leaf 0) (.leaf 166280400)) (.node 211629600 (.leaf 193993800) (.leaf 232792560))) (.node 465585120 (.node 358142400 (.leaf 332560800) (.leaf 387987600)) (.node 517316800 (.leaf 498841200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 905304400 (.node 775975200 (.node 665121600 (.leaf 634888800) (.leaf 698377680)) (.node 872972100 (.leaf 846518400) .empty)) (.node 1034633600 (.node 969969000 (.leaf 931170240) (.leaf 997682400)) (.node 1102701600 (.leaf 1086365280) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 581981400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1481407200 (.node 1357956600 (.node 1293292000 (.leaf 1241560320) (.leaf 1330243200)) (.node 1422621200 (.leaf 1396755360) (.leaf 1454953500))) (.node 1693036800 (.node 1629547920 (.leaf 1551950400) (.leaf 1662804000)) (.node 1810608800 (.leaf 1745944200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2116296000 (.node 2036934900 (.node 1939938000 (.leaf 1862340480) (.leaf 1995364800)) (.node 2095133040 (.leaf 2069267200) .empty)) (.node 2205403200 (.node 2161645200 (.leaf 2148854400) (.leaf 2182430250)) (.node 2483120640 (.leaf 2327925600) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1829084400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1163962800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2764411650 (.node 2660486400 (.node 2618916300 (.leaf 2521919400) (.leaf 2638315680)) (.node 2715913200 (.leaf 2686068000) (.leaf 2751184800))) (.node 2909907000 (.node 2845242400 (.leaf 2793510720) (.leaf 2865139200)) (.node 2993047200 (.leaf 2962814400) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3325608000 (.node 3200897700 (.node 3103900800 (.leaf 3044210400) (.leaf 3185582400)) (.node 3259095840 (.leaf 3223281600) .empty)) (.node 3491888400 (.node 3362559200 (.leaf 3346393050) (.leaf 3402352800)) (.node 3621217600 (.leaf 3597703200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3026303280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3879876000 (.node 3809332800 (.node 3724680960 (.leaf 3685882200) (.leaf 3782879100)) (.node 3841077240 (.leaf 3824449200) .empty)) (.node 4073869800 (.node 3990729600 (.leaf 3928374450) (.leaf 4035071040)) (.node 4157010000 (.leaf 4138534400) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4423058640 (.node 4323290400 (.node 4267863600 (.leaf 4232592000) (.leaf 4288284000)) (.node 4397192800 (.leaf 4364860500) .empty)) (.node 4849845000 (.node 4510355850 (.leaf 4444221600) (.leaf 4655851200)) (.node 4914509600 (.leaf 4888643760) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4190266080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3658168800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2506996800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5268463200 (.node 5121436320 (.node 5043838800 (.leaf 4988412000) (.leaf 5079110400)) (.node 5193064800 (.leaf 5173168000) (.leaf 5237832600))) (.node 5320972800 (.node 5290740000 (.leaf 5276631360) (.leaf 5302497200)) (.node 5431826400 (.leaf 5372136000) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 5819814000 (.node 5690484800 (.node 5587021440 (.leaf 5551207200) (.leaf 5653533600)) (.node 5730278400 (.leaf 5713999200) .empty)) (.node 11818699200 (.node 11794823040 (.leaf 11756024280) (.leaf 11805908400)) (.node 11898286400 (.leaf 11833621800) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5487253200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12156944800 (.node 12027615600 (.node 11972188800 (.leaf 11950018080) (.leaf 11997770400)) (.node 12105213120 (.leaf 12076114050) .empty)) (.node 12304749600 (.node 12221609400 (.leaf 12176841600) (.leaf 12274516800)) (.node 12355912800 (.leaf 12338005680) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12658095450 (.node 12570798240 (.node 12512600100 (.leaf 12486146400) (.leaf 12534984000)) (.node 12637310400 (.leaf 12619807200) .empty)) (.node 12909405600 (.node 12803590800 (.leaf 12674261600) (.leaf 12881188320)) (.node 12969871200 (.leaf 12932920000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12415603200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11930618700 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13385572200 (.node 13136151600 (.node 13094581500 (.leaf 13036383360) (.leaf 13121035200)) (.node 13240076850 (.leaf 13191578400) (.leaf 13302432000))) (.node 13579566000 (.node 13501968480 (.leaf 13468712400) (.leaf 13544294400)) (.node 13634992800 (.leaf 13599986400) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 14161547400 (.node 13822058250 (.node 13734761040 (.leaf 13708895200) (.leaf 13755924000)) (.node 14096882800 (.leaf 13967553600) .empty)) (.node 14300114400 (.node 14258544300 (.leaf 14226212000) (.leaf 14277943680)) (.node 14390812800 (.leaf 14325696000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 13676562900 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 14614199600 (.node 14549535000 (.node 14484870400 (.leaf 14433138720) (.leaf 14504767200)) (.node 14602442400 (.leaf 14588333760) .empty)) (.node 14702688000 (.node 14665931280 (.leaf 14632675200) (.leaf 14683838400)) (.node 14862909600 (.leaf 14743528800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 15237331200 (.node 15041980800 (.node 15002187200 (.leaf 14965236000) (.leaf 15025701600)) (.node 15221052000 (.leaf 15131516400) .empty)) (.node 15400123200 (.node 15297796800 (.leaf 15260845600) (.leaf 15364308960)) (.node 15519504000 (.leaf 15464077200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14898723840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 14404039650 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 12997584600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4966241280 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15962918400 (.node 15713497800 (.node 15674699040 (.leaf 15630357600) (.leaf 15682867200)) (.node 15872220000 (.leaf 15829894080) (.leaf 15907491600))) (.node 16295479200 (.node 16062686640 (.leaf 16036820800) (.leaf 16083849600)) (.node 16528271760 (.leaf 16507108800) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 16812796000 (.node 16761064320 (.node 16683466800 (.leaf 16628040000) (.leaf 16718738400)) (.node 16794320400 (.leaf 16785568800) .empty)) (.node 17022955950 (.node 16916259360 (.leaf 16877460600) (.leaf 16960600800)) (.node 17126881200 (.leaf 17071454400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 16554137600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 17459442000 (.node 17293161600 (.node 17226649440 (.leaf 17168451300) (.leaf 17265448200)) (.node 17353627200 (.leaf 17330112800) (.leaf 17369906400))) (.node 17625722400 (.node 17588771200 (.leaf 17548977600) (.leaf 17604937350)) (.node 17728048800 (.leaf 17692234560) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 18041423400 (.node 17925027120 (.node 17847429600 (.leaf 17765748000) (.leaf 17907120000)) (.node 17988516000 (.leaf 17958283200) .empty)) (.node 18186918750 (.node 18106088000 (.leaf 18086191200) (.leaf 18157819680)) (.node 18235417200 (.leaf 18200145600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 17750432700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 17141997600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 18494075600 (.node 18364746400 (.node 18313014720 (.leaf 18290844000) (.leaf 18332414100)) (.node 18444333600 (.leaf 18429411000) (.leaf 18468209760))) (.node 18835034400 (.node 18768900150 (.leaf 18623404800) (.leaf 18789685200)) (.node 18868449600 (.leaf 18856197360) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 19205386200 (.node 19088989920 (.node 18955965600 (.leaf 18914395500) (.leaf 19011392400)) (.node 19140721600 (.leaf 19122246000) .empty)) (.node 19399380000 (.node 19321782480 (.leaf 19288526400) (.leaf 19350881550)) (.node 19496376900 (.leaf 19469923200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 18882063200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 19709770080 (.node 19658038400 (.node 19593373800 (.leaf 19554575040) (.leaf 19621087200)) (.node 19681552800 (.leaf 19670971320) .empty)) (.node 19916696800 (.node 19848628800 (.leaf 19787367600) (.leaf 19864965120)) (.node 19981361400 (.leaf 19953648000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 20369349000 (.node 20252952720 (.node 20104812000 (.leaf 20078358300) (.leaf 20175355200)) (.node 20316441600 (.leaf 20286208800) .empty)) (.node 20563342800 (.node 20434013600 (.leaf 20414116800) (.leaf 20485745280)) (.node 20618769600 (.leaf 20593188000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 20020160160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 19528709200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 18265262400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 20951330400 (.node 20757336600 (.node 20718537840 (.leaf 20692672000) (.leaf 20739700800)) (.node 20785050000 (.leaf 20772259200) (.leaf 20796135360))) (.node 21145324200 (.node 21117610800 (.leaf 21106525440) (.leaf 21130401600)) (.node 21242321100 (.leaf 21209988800) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 21586219200 (.node 21468647200 (.node 21339318000 (.leaf 21309472800) (.leaf 21416915520)) (.node 21533311800 (.leaf 21488544000) .empty)) (.node 21727305600 (.node 21649708080 (.leaf 21616452000) (.leaf 21667615200)) (.node 21824302500 (.leaf 21797848800) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 21283891200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 22221108000 (.node 21985964000 (.node 21949012800 (.leaf 21931509600) (.leaf 21969797850)) (.node 22192890720 (.leaf 22115293200) .empty)) (.node 22406283900 (.node 22309287000 (.leaf 22281573600) (.leaf 22348085760)) (.node 22447854000 (.leaf 22432737600) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 22813670880 (.node 22697274600 (.node 22580878320 (.leaf 22551779250) (.leaf 22614134400)) (.node 22780414800 (.leaf 22761939200) .empty)) (.node 23020597600 (.node 22946695200 (.leaf 22891268400) (.leaf 22988265300)) (.node 23046463440 (.leaf 23034211200) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 22503280800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 21882500640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 23537914400 (.node 23408585200 (.node 23133760650 (.leaf 23112975600) (.leaf 23279256000)) (.node 23458327200 (.leaf 23434451040) (.leaf 23473249800))) (.node 23628444840 (.node 23589646080 (.leaf 23570246700) (.leaf 23611816800)) (.node 23702515200 (.leaf 23637398400) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 23944377600 (.node 23861237400 (.node 23796572800 (.leaf 23744841120) (.leaf 23816469600)) (.node 23925902000 (.leaf 23914144800) .empty)) (.node 24055231200 (.node 23995540800 (.leaf 23977633680) (.leaf 24014390400)) (.node 24174612000 (.leaf 24152228100) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 23715742050 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 24532754400 (.node 24337404000 (.node 24297723450 (.leaf 24276938400) (.leaf 24313889600)) (.node 24443218800 (.leaf 24353683200) .empty)) (.node 24676011360 (.node 24609499200 (.leaf 24549033600) (.leaf 24637212600)) (.node 24775779600 (.leaf 24711825600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 25183922400 (.node 25089864800 (.node 24986401440 (.leaf 24942060000) (.leaf 25025200200)) (.node 25141596480 (.leaf 25117092000) .empty)) (.node 25374389040 (.node 25274620800 (.leaf 25219194000) (.leaf 25348523200)) (.node 25607181600 (.leaf 25395552000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 24831206400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 24210426240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 23067626400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 20660339700 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 15579194400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 17 20 9311702400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (20 * (maximumGapScale / 10) : ℕ) 0 =
      [0, 0, 2327925600, 2327925600, 4655851200, 4655851200, 9311702400, 9311702400, 18623404800, 18623404800, 20951330400, 20951330400, 20951330400, 30263032800, 30263032800, 34918884000, 34918884000, 34918884000, 37246809600, 37246809600, 37246809600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 20 0 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 17 20 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 17 20 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 17 20 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 17 20 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 17 20 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 17 20 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 17 20 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 17 20 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 17 20 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 17 20 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 17 20 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 17 20 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 17 20 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 17 20 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 17 20 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 17 20 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 17 20 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 17 20 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 17 20 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 17 20 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 17 20 20 phases = true := by
  decide +kernel

theorem exactSample_17_20 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 17 20 (by decide) 9311702400 0 phases ?_ phasesBound witnessGap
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
