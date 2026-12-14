import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 77597520 (.node 51731680 (.node 29099070 (.leaf 0) (.leaf 42325920)) (.node 66512160 (.leaf 58198140) .empty)) (.node 116396280 (.node 98017920 (.leaf 84651840) (.leaf 103463360)) (.node 133024320 (.leaf 126977760) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 232792560 (.node 199536480 (.node 155195040 (.leaf 147026880) (.leaf 166280400)) (.node 219098880 (.leaf 206926720) .empty)) (.node 286513920 (.node 266048640 (.leaf 258658400) (.leaf 271591320)) (.node 301260960 (.leaf 290990700) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 143256960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 426786360 (.node 399072960 (.node 362121760 (.leaf 332560800) (.leaf 387987600)) (.node 413853440 (.leaf 407386980) .empty)) (.node 507911040 (.node 465585120 (.leaf 429770880) (.leaf 494684190)) (.node 520359840 (.leaf 517316800) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 598609440 (.node 573027840 (.node 550236960 (.leaf 543182640) (.leaf 565353360)) (.node 592562880 (.leaf 581981400) .empty)) (.node 631865520 (.node 620780160 (.leaf 602521920) .empty) (.node 669278610 (.leaf 634888800) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 532097280 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 310390080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 750109360 (.node 716284800 (.node 698377680 (.leaf 677214720) (.leaf 710629920)) (.node 737176440 (.leaf 731633760) .empty)) (.node 775975200 (.node 756575820 (.leaf 752099040) (.leaf 759638880)) (.node 827706880 (.leaf 798145920) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 931170240 (.node 895356000 (.node 872972100 (.leaf 864658080) (.leaf 892371480)) (.node 905304400 (.leaf 903782880) .empty)) (.node 985944960 (.node 982901920 (.leaf 964426320) .empty) (.node 1015822080 (.leaf 997682400) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 859541760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 1105764660 (.node 1060499440 (.node 1047566520 (.leaf 1038612960) (.leaf 1058148000)) (.node 1100473920 (.leaf 1086365280) .empty)) (.node 1142799840 (.node 1134863730 (.leaf 1130706720) (.leaf 1138096960)) (.node 1181869920 (.leaf 1163962800) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 1280359080 (.node 1222160940 (.node 1202761560 (.leaf 1197218880) (.leaf 1205043840)) (.node 1263731040 (.leaf 1241560320) .empty)) (.node 1309458150 (.node 1293292000 (.leaf 1287205920) .empty) (.node 1325126880 (.leaf 1323241920) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 1185125760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 1030938480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 672511840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 1468383840 (.node 1430011440 (.node 1372250880 (.leaf 1363499280) (.leaf 1396755360)) (.node 1463267520 (.leaf 1448487040) .empty)) (.node 1529779680 (.node 1500218720 (.leaf 1484052570) (.leaf 1513151640)) (.node 1566059040 (.leaf 1551950400) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 1647455040 (.node 1608384960 (.node 1596291840 (.leaf 1588466880) (.leaf 1603682080)) (.node 1629547920 (.leaf 1611640800) .empty)) (.node 1670628960 (.node 1655413760 (.leaf 1650710880) (.leaf 1662804000)) (.node 1693036800 (.leaf 1687746060) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 1571349780 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 1795828320 (.node 1754897760 (.node 1735362720 (.leaf 1729316160) (.leaf 1745944200)) (.node 1790712000 (.leaf 1758877120) .empty)) (.node 1889727840 (.node 1829084400 (.leaf 1810608800) (.leaf 1862340480)) (.node 1928852640 (.leaf 1901139240) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 2017535520 (.node 1971889920 (.node 1949637690 (.leaf 1935853920) (.leaf 1965803840)) (.node 1995364800 (.leaf 1984862880) .empty)) (.node 2056334280 (.node 2043401360 (.leaf 2036934900) .empty) (.node 2073970080 (.leaf 2061876960) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 1933968960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 1707145440 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 2172730560 (.node 2124232110 (.node 2116296000 (.leaf 2095133040) (.leaf 2120998880)) (.node 2158621920 (.leaf 2128389120) .empty)) (.node 2211529320 (.node 2198596400 (.leaf 2194901280) (.leaf 2200947840)) (.node 2228157360 (.leaf 2220482880) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 2355312960 (.node 2294669520 (.node 2273150880 (.leaf 2261413440) (.leaf 2276193920)) (.node 2353791440 (.leaf 2327925600) .empty)) (.node 2386123740 (.node 2366724360 (.leaf 2363739840) .empty) (.node 2405523120 (.leaf 2394437760) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 2243273760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 2542811040 (.node 2506996800 (.node 2483120640 (.leaf 2460949920) (.leaf 2502520020)) (.node 2527462080 (.leaf 2521919400) .empty)) (.node 2586584000 (.node 2560718160 (.leaf 2548465920) (.leaf 2574411840)) (.node 2597474880 (.leaf 2589817230) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 2677114440 (.node 2656573920 (.node 2638315680 (.leaf 2627230320) (.leaf 2650253760)) (.node 2666532960 (.leaf 2660486400) .empty)) (.node 2693742480 (.node 2690047360 (.leaf 2686068000) .empty) (.node 2715913200 (.leaf 2708858880) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 2624207040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 2431388960 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 2077225920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 1345023680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 2851708860 (.node 2829324960 (.node 2764411650 (.leaf 2751184800) (.leaf 2793510720)) (.node 2845242400 (.leaf 2832309480) .empty)) (.node 2909907000 (.node 2871108240 (.leaf 2860022880) (.leaf 2896974080)) (.node 2939006070 (.leaf 2926535040) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 3039996960 (.node 2987504520 (.node 2968105140 (.leaf 2957834880) (.leaf 2972581920)) (.node 3026303280 (.leaf 3000437440) .empty)) (.node 3103900800 (.node 3059559360 (.leaf 3052169120) (.leaf 3092815440)) (.node 3126071520 (.leaf 3115838880) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 2948705760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 3210086880 (.node 3181498320 (.node 3161077920 (.leaf 3142699560) (.leaf 3174444000)) (.node 3200897700 (.leaf 3192583680) .empty)) (.node 3317293980 (.node 3259095840 (.leaf 3216769920) (.leaf 3301421760)) (.node 3336693360 (.leaf 3325608000) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 3458632320 (.node 3404591190 (.node 3392120160 (.leaf 3375492120) (.leaf 3402352800)) (.node 3438167040 (.leaf 3414290880) .empty)) (.node 7022575560 (.node 7019591040 (.leaf 3491888400) .empty) (.node 7041974940 (.leaf 7026102720) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 3341257920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 3132118080 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 7138971840 (.node 7116801120 (.node 7065938880 (.leaf 7061374320) (.leaf 7100173080)) (.node 7129272150 (.leaf 7127033760) .empty)) (.node 7216569360 (.node 7162848000 (.leaf 7148100960) (.leaf 7183313280)) (.node 7283081520 (.leaf 7249825440) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 7382849760 (.node 7364710080 (.node 7306104960 (.leaf 7303866570) (.leaf 7332965640)) (.node 7371764400 (.leaf 7367199840) .empty)) (.node 7449361920 (.node 7407036000 (.leaf 7391163780) .empty) (.node 7498370880 (.leaf 7491687840) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 7294166880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 7615642320 (.node 7565758200 (.node 7526959440 (.leaf 7515874080) (.leaf 7534013760)) (.node 7604556960 (.leaf 7592618880) .empty)) (.node 7735875840 (.node 7682154480 (.leaf 7648898400) (.leaf 7720953240)) (.node 7759752000 (.leaf 7750622880) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 7863215360 (.node 7837349520 (.node 7811483680 (.leaf 7781922720) (.leaf 7832784960)) (.node 7856748900 (.leaf 7848434880) .empty)) (.node 7914947040 (.node 7879132800 (.leaf 7876148280) .empty) (.node 7957272960 (.leaf 7944046110) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 7769451690 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 7507560060 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 7050288960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 8041924800 (.node 8018410400 (.node 7999598880 (.leaf 7992544560) (.leaf 8014715280)) (.node 8031343320 (.leaf 8022389760) .empty)) (.node 8061973920 (.node 8051883840 (.leaf 8047971360) (.leaf 8058204000)) (.node 8081227440 (.leaf 8070142080) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 8180995680 (.node 8134045920 (.node 8114483520 (.leaf 8110982880) (.leaf 8121873760)) (.node 8173605440 (.leaf 8147739600) .empty)) (.node 8225337120 (.node 8201460960 (.leaf 8186538360) (.leaf 8205937740)) (.node 8277068800 (.leaf 8247507840) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 8084250720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 8422858080 (.node 8344717920 (.node 8322334020 (.leaf 8314020000) (.leaf 8341733400)) (.node 8409631230 (.leaf 8380532160) .empty)) (.node 8458129680 (.node 8435306880 (.leaf 8432263840) (.leaf 8447044320)) (.node 8480300400 (.leaf 8465184000) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 8549835840 (.node 8513556480 (.node 8507509920 (.leaf 8496928440) (.leaf 8509861360)) (.node 8535727200 (.leaf 8517468960) .empty)) (.node 8587458880 (.node 8584225650 (.leaf 8580068640) .empty) (.node 8613324720 (.leaf 8592161760) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 8487974880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 8302934640 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 8713092960 (.node 8671522860 (.node 8652123480 (.leaf 8646580800) (.leaf 8665056400)) (.node 8690922240 (.leaf 8674585920) .empty)) (.node 8742653920 (.node 8729721000 (.leaf 8723594880) (.leaf 8736567840)) (.node 8774488800 (.leaf 8758820070) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 8879373360 (.node 8818729920 (.node 8807318520 (.leaf 8787919140) (.leaf 8810303040)) (.node 8846117280 (.leaf 8820251440) .empty)) (.node 8917745760 (.node 8912629440 (.leaf 8897848960) .empty) (.node 8953560000 (.leaf 8945885520) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 8779605120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 9057746880 (.node 9020711700 (.node 9001312320 (.leaf 8973095040) (.leaf 9015420960)) (.node 9053044000 (.leaf 9045653760) .empty)) (.node 9104775680 (.node 9096816960 (.leaf 9078909840) (.leaf 9100072800)) (.node 9119990880 (.leaf 9112165920) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 9224405190 (.node 9195306120 (.node 9156507360 (.leaf 9142398720) (.leaf 9178678080)) (.node 9208239040 (.leaf 9202152960) .empty)) (.node 9278446320 (.node 9259970720 (.leaf 9240073920) .empty) (.node 9311702400 (.leaf 9287197920) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 9137107980 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 8962513560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 8631231840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 7966678720 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 2741779040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 5 8 2793510720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (5 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 3491888400 =
      [0, 0, 0, 698377680, 698377680, 2793510720, 2793510720, 3957473520, 3957473520, 4190266080, 4190266080, 5121436320, 5121436320, 5819814000, 5819814000, 6285399120, 6285399120, 7682154480, 7682154480, 8846117280, 8846117280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 5 8 3491888400 = 2793510720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 5 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 5 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 5 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 5 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 5 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 5 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 5 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 5 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 5 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 5 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 5 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 5 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 5 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 5 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 5 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 5 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 5 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 5 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 5 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 5 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 5 8 20 phases = true := by
  decide +kernel

theorem exactSample_5_8 :
    ramseyMaxGap ((5 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((2793510720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 5 8 (by decide) 2793510720 3491888400 phases ?_ phasesBound witnessGap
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
