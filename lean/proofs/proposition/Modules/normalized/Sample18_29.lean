import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 365816880 (.node 53721360 (.node 13693680 (.leaf 0) .empty) (.node 349188840 (.leaf 232792560) .empty)) (.node 571399920 (.node 498841200 (.leaf 465585120) .empty) (.node 631865520 (.leaf 581981400) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1081800720 (.node 910007280 (.node 756575820 (.leaf 698377680) .empty) (.node 1064194560 (.leaf 931170240) .empty)) (.node 1191350160 (.node 1163962800 (.leaf 1130706720) .empty) (.node 1248614640 (.leaf 1197218880) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 662563440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1587222000 (.node 1450476720 (.node 1396755360 (.leaf 1271405520) .empty) (.node 1580538960 (.leaf 1571349780) .empty)) (.node 1762572240 (.node 1745944200 (.leaf 1629547920) .empty) (.node 1862340480 (.leaf 1850088240) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2095133040 (.node 1978736760 (.node 1925829360 (.leaf 1895596560) .empty) (.node 2059318800 (.leaf 2028620880) .empty)) (.node 2369006640 (.node 2327925600 (.leaf 2306762640) .empty) (.leaf 2478556080)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1880247600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1263731040 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2726998560 (.node 2645370000 (.node 2593974240 (.leaf 2560718160) .empty) (.node 2668160880 (.leaf 2660486400) .empty)) (.node 2983977360 (.node 2968105140 (.leaf 2793510720) .empty) (.node 3259095840 (.leaf 3026303280) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3546663120 (.node 3375492120 (.node 3322584720 (.leaf 3292351920) .empty) (.node 3491888400 (.leaf 3425376240) .empty)) (.node 3656212560 (.node 3608284680 (.leaf 3558400560) .empty) (.leaf 3661192080)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3277002960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 4057241760 (.node 3885845040 (.node 3785942160 (.leaf 3782879100) .empty) (.node 4055491440 (.leaf 3957473520) .empty)) (.node 4256778240 (.node 4190266080 (.leaf 4123753920) .empty) (.node 4423058640 (.leaf 4380732720) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4772247480 (.node 4673758320 (.node 4655851200 (.leaf 4597653060) .empty) (.node 4719340080 (.leaf 4689107280) .empty)) (.node 4888643760 (.node 4833869040 (.leaf 4822131600) .empty) (.leaf 4943418480)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4494687120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3724680960 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2489089680 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5282600400 (.node 5088180240 (.node 5057947440 (.leaf 5005040040) .empty) (.node 5121436320 (.leaf 5103529200) .empty)) (.node 5587021440 (.node 5396554800 (.leaf 5354228880) .empty) (.node 5712371280 (.leaf 5653533600) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 6011525520 (.node 5891442480 (.node 5819814000 (.leaf 5735162160) .empty) (.node 5994408420 (.leaf 5991345360) .empty)) (.node 6121074960 (.node 6116095440 (.leaf 6052606560) .empty) (.leaf 6218886960)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5720045760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 6500284560 (.node 6401795400 (.node 6351911280 (.leaf 6285399120) .empty) (.node 6484935600 (.leaf 6454702800) .empty)) (.node 6750984240 (.node 6617959920 (.leaf 6518191680) .empty) (.node 6809182380 (.leaf 6793310160) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 7216569360 (.node 7116801120 (.node 7109126640 (.leaf 7050288960) .empty) (.node 7183313280 (.leaf 7131917520) .empty)) (.node 7408280880 (.node 7298731440 (.leaf 7249825440) .empty) (.leaf 7449361920)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 6983776800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 6260894640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 7897039920 (.node 7748666640 (.node 7717968720 (.leaf 7682154480) .empty) (.node 7881690960 (.leaf 7798550760) .empty)) (.node 8031343320 (.node 8014715280 (.leaf 7914947040) .empty) (.node 8190065520 (.leaf 8147739600) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 8505882000 (.node 8380532160 (.node 8326810800 (.leaf 8205937740) .empty) (.node 8476387920 (.leaf 8466297840) .empty)) (.node 8585937360 (.node 8580068640 (.leaf 8528672880) .empty) (.leaf 8613324720)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 8196748560 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 9078909840 (.node 8867280240 (.node 8846117280 (.leaf 8713092960) .empty) (.node 9020711700 (.leaf 8935652880) .empty)) (.node 9205887600 (.node 9195306120 (.leaf 9114724080) .empty) (.node 9311702400 (.leaf 9278446320) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 9835485660 (.node 9723566160 (.node 9544494960 (.leaf 9428098680) .empty) (.node 9777287520 (.leaf 9763593840) .empty)) (.node 10010080080 (.node 9925428240 (.leaf 9873143280) .empty) (.leaf 10043336160)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 9411470640 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 8646580800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 7470524880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4955155920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 10475665200 (.node 10264035600 (.node 10242872640 (.leaf 10176360480) .empty) (.node 10402151760 (.leaf 10332408240) .empty)) (.node 10675201680 (.node 10671701040 (.leaf 10602642960) .empty) (.node 10808226000 (.leaf 10708457760) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 11174042880 (.node 11057646600 (.node 11050799760 (.leaf 10941250320) .empty) (.node 11120321520 (.leaf 11074274640) .empty)) (.node 11406835440 (.node 11279857680 (.leaf 11232241020) .empty) (.node 11573115840 (.leaf 11550092400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 10824854040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 23634570960 (.node 23512048560 (.node 23427396720 (.leaf 23375111760) .empty) (.node 23611816800 (.leaf 23545304640) .empty)) (.node 23766004080 (.node 23744841120 (.leaf 23678328960) .empty) (.node 23904120240 (.leaf 23834376720) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 24310194480 (.node 24104611440 (.node 24013447920 (.leaf 23977633680) .empty) (.node 24210426240 (.leaf 24177170160) .empty)) (.node 24552768240 (.node 24443218800 (.leaf 24326822520) .empty) (.leaf 24559615080)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 23919435540 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 11639628000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 24908803920 (.node 24676011360 (.node 24662317680 (.leaf 24622290000) .empty) (.node 24781826160 (.leaf 24734209500) .empty)) (.node 25075084320 (.node 25052060880 (.leaf 25008572160) .empty) (.node 25162759440 (.leaf 25141596480) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 25706949840 (.node 25501366800 (.node 25374389040 (.leaf 25231132080) .empty) (.node 25607181600 (.leaf 25548983460) .empty)) (.node 25839974160 (.node 25730424720 (.leaf 25723577880) .empty) (.leaf 25956370440)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 25208108640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 26517188880 (.node 26178581520 (.node 26109523440 (.leaf 26072766720) .empty) (.node 26448816240 (.leaf 26305559280) .empty)) (.node 26671376160 (.node 26604864000 (.leaf 26538351840) .empty) (.node 26945738820 (.leaf 26771144400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 27369753840 (.node 27127180080 (.node 27057658320 (.leaf 27017630640) .empty) (.node 27353125800 (.leaf 27236729520) .empty)) (.node 27575336880 (.node 27502778160 (.leaf 27469522080) .empty) (.leaf 27666500400)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 27003936960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 25972998480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 24576243120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 28045377360 (.node 27913944240 (.node 27845571600 (.leaf 27760512780) .empty) (.node 28001619360 (.leaf 27935107200) .empty)) (.node 28167899760 (.node 28134643680 (.leaf 28068131520) .empty) (.node 28201155840 (.leaf 28195287120) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 28591158960 (.node 28314926640 (.node 28304836560 (.leaf 28275342480) .empty) (.node 28454413680 (.leaf 28400692320) .empty)) (.node 28766509200 (.node 28749881160 (.leaf 28633484880) .empty) (.leaf 28866277440)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 28252551600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 29157268140 (.node 29032557840 (.node 28982673720 (.leaf 28972092240) .empty) (.node 29099070000 (.leaf 29063255760) .empty)) (.node 29482493040 (.node 29331862560 (.leaf 29310699600) .empty) (.node 29564655120 (.leaf 29531399040) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 29972042100 (.node 29664423360 (.node 29649306960 (.leaf 29597911200) .empty) (.node 29797447680 (.leaf 29672097840) .empty)) (.node 30146636520 (.node 30030240240 (.leaf 29987914320) .empty) (.leaf 30163264560)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 29592042480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 28899533520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 30429313200 (.node 30296288880 (.node 30280939920 (.leaf 30263032800) .empty) (.node 30379429080 (.leaf 30326521680) .empty)) (.node 30520329840 (.node 30495825360 (.leaf 30460011120) .empty) (.node 30660149520 (.leaf 30562337520) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 31046062320 (.node 30889782000 (.node 30786816060 (.leaf 30769698960) .empty) (.node 30994666560 (.leaf 30961410480) .empty)) (.node 31127690880 (.node 31068853200 (.leaf 31061178720) .empty) (.leaf 31194203040)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 30728617920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 31723277040 (.node 31659788160 (.node 31498624080 (.leaf 31426995600) .empty) (.node 31693044240 (.leaf 31677695280) .empty)) (.node 31892580720 (.node 31826068560 (.leaf 31776184440) .empty) (.node 31959092880 (.leaf 31947355440) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 32358165840 (.node 32125373280 (.node 32061884400 (.leaf 32056904880) .empty) (.node 32286537360 (.leaf 32183571420) .empty)) (.node 32524446240 (.node 32456183760 (.leaf 32400491760) .empty) (.leaf 32590958400)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 32008977000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 31384669680 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 30250780560 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 27702314640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 10109848320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 18 29 9311702400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (18 * maximumGapScale : ℕ) 21
      (29 * (maximumGapScale / 10) : ℕ) 11174042880 =
      [0, 0, 9311702400, 9311702400, 10010080080, 12803590800, 14898723840, 20485745280, 23046463440, 23279256000, 23977633680, 23977633680, 25141596480, 25141596480, 26771144400, 28866277440, 31426995600, 31426995600, 32358165840, 34453298880, 37945187280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 18 29 11174042880 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 18 29 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 18 29 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 18 29 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 18 29 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 18 29 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 18 29 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 18 29 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 18 29 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 18 29 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 18 29 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 18 29 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 18 29 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 18 29 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 18 29 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 18 29 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 18 29 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 18 29 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 18 29 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 18 29 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 18 29 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 18 29 20 phases = true := by
  decide +kernel

theorem exactSample_18_29 :
    ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 18 29 (by decide) 9311702400 11174042880 phases ?_ phasesBound witnessGap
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
