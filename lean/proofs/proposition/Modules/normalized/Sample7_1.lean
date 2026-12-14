import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 105814800 (.node 25865840 (.node 21162960 (.leaf 0) .empty) (.node 77597520 (.leaf 58198140) .empty)) (.node 174594420 (.node 129329200 (.leaf 125349840) .empty) (.node 257297040 (.leaf 232792560) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 387987600 (.node 336255920 (.node 310390080 (.leaf 271591320) .empty) (.node 369729360 (.leaf 349188840) .empty)) (.node 436486050 (.node 402096240 (.leaf 397116720) .empty) (.node 465585120 (.leaf 447678000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 268606800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 594914320 (.node 543182640 (.node 523783260 (.leaf 491450960) .empty) (.node 590934960 (.leaf 571399920) .empty)) (.node 722882160 (.node 698377680 (.leaf 656051760) .empty) (.node 737176440 (.leaf 734191920) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 913263120 (.node 853572720 (.node 835314480 (.leaf 814773960) .empty) (.node 902071170 (.leaf 862701840) .empty)) (.node 957036080 (.node 952333200 (.leaf 931170240) .empty) (.leaf 989368380)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 775975200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 486748080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1121636880 (.node 1056520080 (.node 1047566520 (.leaf 1036985040) .empty) (.node 1114953840 (.leaf 1060499440) .empty)) (.node 1215694480 (.node 1202761560 (.leaf 1163962800) .empty) (.node 1241560320 (.leaf 1235591280) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 1396755360 (.node 1355674320 (.node 1328286960 (.leaf 1319157840) .empty) (.node 1378848240 (.leaf 1367656290) .empty)) (.node 1454953500 (.node 1422621200 (.leaf 1417918320) .empty) (.leaf 1474352880)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 1280359080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1629547920 (.node 1542250710 (.node 1526084560 (.leaf 1522105200) .empty) (.node 1587222000 (.leaf 1580538960) .empty)) (.node 1701176400 (.node 1681279600 (.leaf 1668346680) .empty) (.node 1745944200 (.leaf 1707145440) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 1883503440 (.node 1836474640 (.node 1821259440 (.leaf 1793872080) .empty) (.node 1862340480 (.leaf 1844433360) .empty)) (.node 1939938000 (.node 1920538620 (.leaf 1888206320) .empty) (.leaf 1968155280)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 1784742960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1502570160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1008767760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 2133931800 (.node 2052807120 (.node 2007835830 (.leaf 1987690320) .empty) (.node 2120998880 (.leaf 2095133040) .empty)) (.node 2166761520 (.node 2146864720 (.leaf 2137458960) .empty) (.node 2211529320 (.leaf 2172730560) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 2353791440 (.node 2310018480 (.node 2302059760 (.leaf 2286844560) .empty) (.node 2327925600 (.leaf 2314231920) .empty)) (.node 2433740400 (.node 2405523120 (.leaf 2386123740) .empty) (.node 2473420950 (.leaf 2438195760) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 2250328080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 2632346640 (.node 2586584000 (.node 2560718160 (.leaf 2518392240) .empty) (.node 2603044080 (.leaf 2599516920) .empty)) (.node 2715913200 (.node 2677114440 (.leaf 2638315680) .empty) (.node 2752429680 (.leaf 2735312580) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 2851708860 (.node 2793510720 (.node 2779817040 (.leaf 2775603600) .empty) (.node 2830267440 (.leaf 2819376560) .empty)) (.node 2939006070 (.node 2899325520 (.leaf 2871108240) .empty) (.leaf 2948705760)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 2767644880 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 2489089680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 3068629200 (.node 3026303280 (.node 2987504520 (.leaf 2983977360) .empty) (.node 3065102040 (.leaf 3052169120) .empty)) (.node 3142699560 (.node 3103900800 (.leaf 3097931760) .empty) (.node 3200897700 (.leaf 3181498320) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 3295852560 (.node 3259095840 (.node 3245402160 (.leaf 3241188720) .empty) (.node 3284961680 (.leaf 3272789520) .empty)) (.node 3364910640 (.node 3336693360 (.leaf 3317293980) .empty) (.leaf 3404591190)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 3233230000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 7012875870 (.node 3453089640 (.node 3449562480 (.leaf 3420259920) .empty) (.node 7001683920 (.leaf 3491888400) .empty)) (.node 7079632560 (.node 7061374320 (.leaf 7047265680) .empty) (.node 7107019920 (.leaf 7100173080) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 7274767500 (.node 7180755120 (.node 7138971840 (.leaf 7118551440) .empty) (.node 7268301040 (.leaf 7216569360) .empty)) (.node 7343547120 (.node 7324012080 (.leaf 7320032720) .empty) (.leaf 7371764400)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 7113106000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 3414290880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 2954674800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 1972610640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 7526959440 (.node 7478460990 (.node 7449361920 (.leaf 7428198960) .empty) (.node 7512850800 (.leaf 7503083280) .empty)) (.node 7565758200 (.node 7552825280 (.leaf 7545217680) .empty) (.node 7578691120 (.leaf 7572605040) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 7740352620 (.node 7653055410 (.node 7646340240 (.leaf 7604556960) .empty) (.node 7733886160 (.leaf 7682154480) .empty)) (.node 7809132240 (.node 7789597200 (.leaf 7785617840) .empty) (.node 7856748900 (.leaf 7837349520) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 7584136560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 8018410400 (.node 7976208240 (.node 7968668400 (.leaf 7914947040) .empty) (.node 7992544560 (.leaf 7978435920) .empty)) (.node 8063087760 (.node 8038190160 (.leaf 8031343320) .empty) (.node 8070142080 (.leaf 8065577520) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 8255182320 (.node 8199471280 (.node 8147739600 (.leaf 8118640530) .empty) (.node 8251202960 (.leaf 8205937740) .empty)) (.node 8359369200 (.node 8322334020 (.leaf 8302934640) .empty) (.leaf 8380532160)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 8111925360 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 7893784080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 8496928440 (.node 8444021040 (.node 8441793360 (.leaf 8434253520) .empty) (.node 8483995520 (.leaf 8458129680) .empty)) (.node 8531162640 (.node 8528672880 (.leaf 8503775280) .empty) (.node 8577510480 (.leaf 8535727200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 8768519760 (.node 8671522860 (.node 8665056400 (.leaf 8613324720) .empty) (.node 8756581680 (.leaf 8716788080) .empty)) (.node 8846117280 (.node 8833865040 (.leaf 8824954320) .empty) (.leaf 8884916040)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 8584225650 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 9001312320 (.node 8962513560 (.node 8923714800 (.leaf 8909606160) .empty) (.node 8996747760 (.leaf 8994258000) .empty)) (.node 9049810770 (.node 9043095600 (.leaf 9024135120) .empty) (.node 9130641520 (.leaf 9078909840) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 9299450160 (.node 9222166800 (.node 9195306120 (.leaf 9182373200) .empty) (.node 9290539440 (.leaf 9234104880) .empty)) (.node 9363434080 (.node 9350501160 (.leaf 9311702400) .empty) (.leaf 9365423760)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 9137107980 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 8899838640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 8419330920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 9489720240 (.node 9459843120 (.node 9428098680 (.leaf 9389299920) .empty) (.node 9466897440 (.leaf 9462332880) .empty)) (.node 9544494960 (.node 9515395890 (.leaf 9508680720) .empty) (.node 9602693100 (.leaf 9596226640) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 9816086280 (.node 9691521840 (.node 9689990310 (.leaf 9687751920) .empty) (.node 9777287520 (.leaf 9699690000) .empty)) (.node 9840776400 (.node 9831008880 (.leaf 9829019200) .empty) (.node 9893683800 (.leaf 9854885040) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 9647958320 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 10113543440 (.node 10010080080 (.node 9982692720 (.leaf 9955305360) .empty) (.node 10068278220 (.leaf 10061811760) .empty)) (.node 10157106960 (.node 10155575430 (.leaf 10153337040) .empty) (.node 10242872640 (.leaf 10165275120) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 10359268920 (.node 10296594000 (.node 10294604320 (.leaf 10281671400) .empty) (.node 10320470160 (.leaf 10306361520) .empty)) (.node 10448277840 (.node 10420890480 (.leaf 10391013360) .empty) (.leaf 10475665200)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 10268738480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 9925428240 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 10630860240 (.node 10579128560 (.node 10549178640 (.leaf 10533863340) .empty) (.node 10621160550 (.leaf 10618922160) .empty)) (.node 10747256520 (.node 10734323600 (.leaf 10708457760) .empty) (.node 10771946640 (.leaf 10762179120) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 10941250320 (.node 10883052180 (.node 10856598480 (.leaf 10824854040) .empty) (.node 10913862960 (.leaf 10889518640) .empty)) (.node 11014763760 (.node 10999448460 (.leaf 10992982000) .empty) (.leaf 11025902160)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 10786055280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 11212841640 (.node 11135244120 (.node 11096445360 (.leaf 11086745670) .empty) (.node 11199908720 (.leaf 11174042880) .empty)) (.node 11290439160 (.node 11263578480 (.leaf 11251640400) .empty) (.node 11348637300 (.leaf 11322183600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 11550092400 (.node 11458567120 (.node 11406835440 (.leaf 11379448080) .empty) (.node 11491487280 (.leaf 11465033580) .empty)) (.node 11600829240 (.node 11562030480 (.leaf 11552330790) .empty) (.leaf 11639628000)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 11355103760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 11084507280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 10527396880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 9375191280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 7391163780 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 7 1 3491888400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (7 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 1163962800, 1163962800, 3259095840, 3259095840, 4423058640, 4423058640, 4888643760, 4888643760, 6052606560, 6052606560, 6750984240, 6750984240, 6983776800, 8380532160, 8380532160, 11872420560, 11872420560, 14898723840, 14898723840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 7 1 11639628000 = 3491888400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 7 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 7 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 7 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 7 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 7 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 7 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 7 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 7 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 7 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 7 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 7 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 7 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 7 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 7 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 7 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 7 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 7 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 7 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 7 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 7 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 7 1 20 phases = true := by
  decide +kernel

theorem exactSample_7_1 :
    ramseyMaxGap ((7 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((3491888400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 7 1 (by decide) 3491888400 11639628000 phases ?_ phasesBound witnessGap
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
