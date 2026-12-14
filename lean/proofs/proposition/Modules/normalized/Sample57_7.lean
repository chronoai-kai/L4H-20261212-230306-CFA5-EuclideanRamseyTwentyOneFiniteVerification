import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 260179920 (.node 155195040 (.node 89535600 (.leaf 77597520) .empty) (.leaf 232792560)) (.node 432329040 (.leaf 290990700) (.leaf 465585120))) (.node 1008767760 (.node 872972100 (.leaf 698377680) (.leaf 994659120)) (.node 1163962800 (.leaf 1030938480) (.leaf 1547385840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2918860560 (.node 2095133040 (.node 1968155280 (.leaf 1862340480) (.leaf 2061876960)) (.node 2361181680 (.leaf 2357024670) (.leaf 2560718160))) (.node 3491888400 (.node 3092815440 (.leaf 2941651440) (.leaf 3348631440)) (.node 3550086540 (.leaf 3519275760) (.leaf 3691424880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1784742960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4806481680 (.node 4253754960 (.node 4132067940 (.node 3957473520 (.leaf 3841077240) .empty) (.leaf 4190266080)) (.node 4290034320 (.leaf 4267863600) (.leaf 4423058640))) (.node 5227251120 (.node 5043838800 (.leaf 5021668080) (.leaf 5121436320)) (.node 5354228880 (.leaf 5320972800) (.leaf 5616120510))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6351911280 (.node 6177956400 (.leaf 5819814000) (.leaf 6200747280)) (.node 6750984240 (.leaf 6607727280) (.leaf 6950520720))) (.node 7391163780 (.node 7100173080 (.leaf 7037498160) (.leaf 7216569360)) (.node 7512850800 (.leaf 7449361920) (.leaf 7526959440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5620277520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8613324720 (.node 8380532160 (.node 8280763920 (.node 8065577520 (.leaf 7682154480) .empty) (.leaf 8302934640)) (.node 8486346960 (.leaf 8458129680) (.leaf 8580068640))) (.node 9437052240 (.node 9078909840 (.leaf 8875216350) (.leaf 9352783440)) (.node 9660891240 (.leaf 9611007120) (.leaf 9866823120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10771946640 (.node 10359268920 (.node 10242872640 (.leaf 10209616560) (.leaf 10296594000)) (.node 10650259620 (.leaf 10475665200) (.leaf 10708457760))) (.node 11562030480 (.node 11324673360 (.leaf 10941250320) (.leaf 11539859760)) (.node 11717225520 (.leaf 11639628000) (.leaf 11745442800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10010080080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13125918960 (.node 12611879280 (.node 12134312190 (.leaf 11872420560) (.leaf 12338005680)) (.node 12919987080 (.leaf 12870102960) (.leaf 13057546320))) (.node 13618364760 (.node 13468712400 (.leaf 13269175920) (.leaf 13555689840)) (.node 13851157320 (.leaf 13734761040) (.leaf 13909355460))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14976321360 (.node 14665931280 (.node 14200346160 (.leaf 14031042480) (.leaf 14499650880)) (.node 14821126320 (.leaf 14798955600) (.leaf 14898723840))) (.node 15393408030 (.node 15098260320 (.leaf 15004538640) (.leaf 15131516400)) (.node 15752296560 (.leaf 15597101520) (.leaf 15870975120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13967553600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11839164480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7549130160 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17158181040 (.node 16727808240 (.node 16385014800 (.node 16316642160 (.leaf 16179082920) .empty) (.leaf 16528271760)) (.node 16877460600 (.leaf 16814785680) (.leaf 16993856880))) (.node 17290138320 (.node 17226649440 (.leaf 17168451300) (.leaf 17244556560)) (.node 17758746720 (.leaf 17459442000) (.leaf 17925027120))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19130070960 (.node 18390612240 (.node 18235417200 (.leaf 18157819680) (.leaf 18263634480)) (.node 18943494570 (.leaf 18856197360) (.leaf 19011392400))) (.node 19644110640 (.node 19438178760 (.leaf 19388294640) (.leaf 19575738000)) (.node 19986904080 (.leaf 19787367600) (.leaf 20073881520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18058051440 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21017842560 (.node 20485745280 (.node 20417276880 (.leaf 20252952720) (.leaf 20427547140)) (.node 20549234160 (.leaf 20503652400) (.leaf 20718537840))) (.node 21494513040 (.node 21317147280 (.leaf 21184122960) (.leaf 21416915520)) (.node 22048781040 (.leaf 21649708080) (.leaf 22115293200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23201658480 (.node 22697274600 (.node 22580878320 (.leaf 22270488240) (.leaf 22647390480)) (.node 23046463440 (.leaf 22834833840) (.leaf 23124060960))) (.node 23512048560 (.node 23332977360 (.leaf 23245999920) (.leaf 23395652280)) (.node 23686642980 (.leaf 23676372720) (.leaf 23744841120))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22202590410 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20136556440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24963578640 (.node 24576243120 (.node 24276938400 (.node 23977633680 (.leaf 23808330000) .empty) (.leaf 24443218800)) (.node 24753608880 (.leaf 24676011360) (.leaf 24908803920))) (.node 25461686250 (.node 25307876880 (.leaf 25120433520) (.leaf 25374389040)) (.node 25906486320 (.leaf 25839974160) (.leaf 25956370440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26945738820 (.node 26505095760 (.node 26383156800 (.leaf 26305559280) (.leaf 26460754320)) (.node 26654748120 (.leaf 26592073200) (.leaf 26935468560))) (.node 27120333240 (.node 27021844080 (.leaf 27003936960) (.leaf 27067425840)) (.node 27451614960 (.leaf 27236729520) (.leaf 27536034240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26093929680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28720782090 (.node 28222674480 (.node 28012704720 (.leaf 27935107200) (.leaf 28167899760)) (.node 28566972720 (.leaf 28379529360) (.leaf 28633484880))) (.node 29353025520 (.node 29165582160 (.leaf 29099070000) (.leaf 29215466280)) (.node 29642252640 (.leaf 29564655120) (.leaf 29719850160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 30728617920 (.node 30280939920 (.node 30204834660 (.leaf 30030240240) (.leaf 30263032800)) (.node 30495825360 (.leaf 30326521680) (.leaf 30710710800))) (.node 31194203040 (.node 30795130080 (.leaf 30786816060) (.leaf 30961410480)) (.node 31426995600 (.leaf 31271800560) (.leaf 31481770320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29851169040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27702314640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23762748240 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16129198800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 32768976240 (.node 32358165840 (.node 31892580720 (.node 31826068560 (.leaf 31776184440) .empty) (.leaf 31979877930)) (.node 32474562120 (.leaf 32424678000) (.leaf 32612121360))) (.node 33289336080 (.node 32978946000 (.leaf 32823750960) (.leaf 33056543520)) (.node 33463930500 (.leaf 33455616480) (.leaf 33522128640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 68702904270 (.node 68208220080 (.node 67827286800 (.leaf 33754921200) (.leaf 67850077680)) (.node 68407756560 (.leaf 68279848560) (.leaf 68673805200))) (.node 68984195280 (.node 68800782960 (.leaf 68707061280) (.leaf 68906597760)) (.node 69604975440 (.leaf 69139390320) (.leaf 69737999760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33540035760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 70613743200 (.node 70336609200 (.node 70186956840 (.leaf 70070560560) (.leaf 70303353120)) (.node 70508758320 (.leaf 70477947540) (.leaf 70536145680))) (.node 71086382640 (.node 70691340720 (.leaf 70679402640) (.leaf 70768938240)) (.node 71367547680 (.leaf 71109173520) (.leaf 71467315920))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 72243291120 (.node 71962000110 (.node 71795964240 (.leaf 71666852400) (.leaf 71932901040)) (.node 72059878800 (.leaf 71966157120) (.leaf 72165693600))) (.node 73329656400 (.node 72864071280 (.leaf 72398486160) (.leaf 72997095600)) (.node 73446052680 (.leaf 73371982320) (.leaf 73562448960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 71538944400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 69895966140 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 74368269360 (.node 73950436560 (.node 73795241520 (.node 73767854160 (.leaf 73737043380) .empty) (.leaf 73872839040)) (.node 74260826640 (.leaf 74028034080) (.leaf 74345478480))) (.node 74925948240 (.node 74726411760 (.leaf 74626643520) (.leaf 74798040240)) (.node 75191996880 (.leaf 75055060080) (.leaf 75221095950))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 76705148520 (.node 76006770840 (.node 75502386960 (.leaf 75424789440) (.leaf 75657582000)) (.node 76588752240 (.leaf 76256191440) (.leaf 76631078160))) (.node 77054337360 (.node 76854800880 (.leaf 76821544800) (.leaf 76996139220)) (.node 77287129920 (.leaf 77209532400) (.leaf 77519922480))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 75318974640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 78480191790 (.node 78057136080 (.node 77885739360 (.leaf 77627365200) (.leaf 77985507600)) (.node 78314155920 (.leaf 78185044080) (.leaf 78451092720))) (.node 78761482800 (.node 78578070480 (.leaf 78486906960) (.leaf 78683885280)) (.node 79265866680 (.leaf 78916677840) (.leaf 79515287280))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 80468628240 (.node 80113896720 (.node 79964244360 (.leaf 79890174000) (.leaf 80080640640)) (.node 80255235060 (.leaf 80197036920) (.leaf 80313433200))) (.node 80863670160 (.node 80779018320 (.leaf 80546225760) (.leaf 80845530480)) (.node 81144835200 (.leaf 80886461040) (.leaf 81244603440))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 79601361840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 77604574320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 73595705040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 82524962520 (.node 81746002800 (.node 81710188560 (.node 81573251760 (.leaf 81444139920) .empty) (.leaf 81739287630)) (.node 82098176160 (.leaf 82020578640) (.leaf 82175773680))) (.node 83149269840 (.node 82860457680 (.leaf 82774383120) (.leaf 83106943920)) (.node 83339736480 (.leaf 83223340200) (.leaf 83372992560))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 84503699280 (.node 84038114160 (.node 83727724080 (.leaf 83572529040) (.leaf 83805321600)) (.node 84122766000 (.leaf 84104626320) (.leaf 84403931040))) (.node 85279674480 (.node 84969284400 (.leaf 84575327760) (.leaf 85005098640)) (.node 85357272000 (.leaf 85289374170) (.leaf 85434869520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 83514330900 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86831624880 (.node 86408365680 (.node 86119553520 (.leaf 86033478960) (.leaf 86366039760)) (.node 86598832320 (.leaf 86482436040) (.leaf 86773426740))) (.node 87363722160 (.node 87064417440 (.leaf 86986819920) (.leaf 87297210000)) (.node 87406759440 (.leaf 87381861840) (.leaf 87663026880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89043154200 (.node 88538770320 (.node 88228380240 (.leaf 87834423600) (.leaf 88264194480)) (.node 88616367840 (.leaf 88548470010) (.leaf 88693965360))) (.node 89625135600 (.node 89378649360 (.leaf 89292574800) (.leaf 89469940560)) (.node 89741531880 (.leaf 89667461520) (.leaf 89857928160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 87762795120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85784058360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91021890960 (.node 90622818000 (.node 90323513280 (.node 90245915760 (.leaf 90090720720) .empty) (.leaf 90556305840)) (.node 90665855280 (.leaf 90640957680) (.leaf 90922122720))) (.node 91807565850 (.node 91487476080 (.leaf 91093519440) (.leaf 91523290320)) (.node 92302250040 (.leaf 91953061200) (.leaf 92551670640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93582609120 (.node 93291618420 (.node 92926557360 (.leaf 92884231440) (.leaf 93000627720)) (.node 93466212840 (.leaf 93349816560) (.leaf 93505011600))) (.node 94746571920 (.node 93924951120 (.leaf 93881913840) (.leaf 94280986800)) (.node 95066661690 (.leaf 94782386160) (.leaf 95212157040))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92729036400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96841704960 (.node 96185653200 (.node 95988132240 (.leaf 95810766480) (.leaf 96143327280)) (.node 96608912400 (.leaf 96550714260) (.leaf 96764107440))) (.node 97141009680 (.node 97074497520 (.leaf 96919302480) (.leaf 97132695660)) (.node 97497756720 (.leaf 97184046960) (.leaf 97540082640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 99069862320 (.node 98325757530 (.node 98041482000 (.leaf 98005667760) (.leaf 98122064040)) (.node 98820441720 (.leaf 98471252880) (.leaf 98901023760))) (.node 99809810100 (.node 99444749040 (.leaf 99402423120) (.leaf 99801496080)) (.node 100023203280 (.leaf 99868008240) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 97872643440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 95561345880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90032522580 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 81316231920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 31638625200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 7 29597911200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 24276938400 =
      [0, 4190266080, 4788875520, 9511238880, 12005444880, 15597101520, 45195012720, 45195012720, 47589450480, 56867896800, 61058162880, 65348197200, 66545416080, 72464998320, 77619690720, 96575656320, 99568703520, 103260128400, 106785272880, 123247032480, 125042860800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 7 24276938400 = 29597911200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 7 20 phases = true := by
  decide +kernel

theorem exactSample_57_7 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((29597911200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 7 (by decide) 29597911200 24276938400 phases ?_ phasesBound witnessGap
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
