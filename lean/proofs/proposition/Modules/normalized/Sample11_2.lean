import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 199536480 (.node 155195040 (.node 29099070 (.leaf 0) (.leaf 71628480)) (.node 191711520 (.leaf 179071200) .empty)) (.node 310390080 (.node 266048640 (.leaf 232792560) (.leaf 290990700)) (.node 399072960 (.leaf 332560800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 646646000 (.node 569048480 (.node 543182640 (.leaf 465585120) (.leaf 552882330)) (.node 620780160 (.leaf 588107520) .empty)) (.node 731633760 (.node 698377680 (.leaf 672511840) (.leaf 724243520)) (.node 766846080 (.leaf 764889840) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 426786360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1004683680 (.node 931170240 (.node 814773960 (.leaf 798145920) (.leaf 895356000)) (.node 1002798720 (.leaf 960269310) .empty)) (.node 1122881760 (.node 1105764660 (.leaf 1086365280) (.leaf 1110241440)) (.node 1138096960 (.leaf 1130706720) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1357956600 (.node 1241560320 (.node 1217684160 (.leaf 1197218880) (.leaf 1222160940)) (.node 1341980640 (.leaf 1263731040) .empty)) (.node 1500218720 (.node 1474352880 (.leaf 1396755360) .empty) (.node 1577816240 (.leaf 1551950400) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1163962800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 775975200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1745944200 (.node 1696060080 (.node 1655413760 (.leaf 1629547920) (.leaf 1662804000)) (.node 1707145440 (.leaf 1698016320) .empty)) (.node 1901139240 (.node 1862340480 (.leaf 1826526240) (.leaf 1891439550)) (.node 1935853920 (.leaf 1933968960) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2148854400 (.node 2069267200 (.node 2041411680 (.leaf 2036934900) (.leaf 2061876960)) (.node 2128389120 (.leaf 2095133040) .empty)) (.node 2211529320 (.node 2172730560 (.leaf 2153331180) (.leaf 2194901280)) (.node 2289126840 (.leaf 2273150880) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2017535520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2586584000 (.node 2527462080 (.node 2444321880 (.leaf 2352430080) (.leaf 2483120640)) (.node 2560718160 (.leaf 2534852320) .empty)) (.node 2638315680 (.node 2627230320 (.leaf 2593974240) (.leaf 2629186560)) (.node 2793510720 (.leaf 2677114440) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 2972581920 (.node 2926535040 (.node 2848285440 (.leaf 2832309480) (.leaf 2865139200)) (.node 2968105140 (.leaf 2948705760) .empty)) (.node 3026303280 (.node 3000437440 (.leaf 2993047200) .empty) (.node 3080024640 (.leaf 3059559360) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 2822609790 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2327925600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1603682080 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3259095840 (.node 3204321120 (.node 3126071520 (.leaf 3103900800) (.leaf 3187467360)) (.node 3229996770 (.leaf 3220297080) .empty)) (.node 3458632320 (.node 3375492120 (.leaf 3283600320) (.leaf 3414290880)) (.node 3491888400 (.leaf 3466022560) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7183313280 (.node 7138971840 (.node 7116801120 (.leaf 7100173080) (.leaf 7127033760)) (.node 7150057200 (.leaf 7148100960) .empty)) (.node 7268301040 (.node 7216569360 (.leaf 7190703520) (.leaf 7242435200)) (.node 7326839520 (.leaf 7294166880) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7019591040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 7507560060 (.node 7371764400 (.node 7362064710 (.leaf 7345898560) (.leaf 7367199840)) (.node 7488160680 (.leaf 7449361920) .empty)) (.node 7648898400 (.node 7582386240 (.leaf 7515874080) (.leaf 7623956340)) (.node 7715410560 (.leaf 7682154480) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 8014715280 (.node 7843318560 (.node 7743415680 (.leaf 7735875840) (.leaf 7759752000)) (.node 7950761280 (.leaf 7914947040) .empty)) (.node 8058204000 (.node 8047971360 (.leaf 8031343320) .empty) (.node 8081227440 (.leaf 8070142080) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 7723235520 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7332965640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 8298370080 (.node 8251202960 (.node 8173605440 (.leaf 8147739600) (.leaf 8225337120)) (.node 8293234950 (.leaf 8277068800) .empty)) (.node 8419330920 (.node 8328800480 (.leaf 8302934640) (.leaf 8380532160)) (.node 8447044320 (.leaf 8438730300) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 8774488800 (.node 8654405760 (.node 8580068640 (.leaf 8555126580) (.leaf 8613324720)) (.node 8690922240 (.leaf 8674585920) .empty)) (.node 8881931520 (.node 8873504640 (.leaf 8846117280) .empty) (.node 8962513560 (.leaf 8945885520) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 8513556480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 9104775680 (.node 9078909840 (.node 9001312320 (.leaf 8989374240) (.leaf 9012397680)) (.node 9096816960 (.leaf 9091162080) .empty)) (.node 9224405190 (.node 9182373200 (.leaf 9156507360) (.leaf 9208239040)) (.node 9234104880 (.leaf 9229540320) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 9511238880 (.node 9378214560 (.node 9350501160 (.leaf 9311702400) (.leaf 9369900540)) (.node 9486296820 (.leaf 9444726720) .empty)) (.node 9631792170 (.node 9622092480 (.leaf 9544494960) .empty) (.node 9705659040 (.leaf 9673824160) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 9259970720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 8979141600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 8114483520 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3084501420 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 9920544480 (.node 9877055760 (.node 9813101760 (.leaf 9804674880) (.leaf 9843799680)) (.node 9910311840 (.leaf 9893683800) .empty)) (.node 10022332320 (.node 9943567920 (.leaf 9932482560) (.leaf 10010080080)) (.node 10035945920 (.leaf 10027987200) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 10242872640 (.node 10160710560 (.node 10139409280 (.leaf 10113543440) (.leaf 10155575430)) (.node 10191140960 (.leaf 10165275120) .empty)) (.node 10379809440 (.node 10309384800 (.leaf 10301070780) (.leaf 10375896960)) (.node 10436866440 (.leaf 10417467060) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 10087677600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 10735845120 (.node 10562962410 (.node 10475665200 (.leaf 10442409120) (.leaf 10553262720)) (.node 10708457760 (.leaf 10604994400) .empty)) (.node 10824854040 (.node 10774969920 (.leaf 10744272000) (.leaf 10808226000)) (.node 10851714720 (.leaf 10841482080) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 11122311200 (.node 11066600160 (.node 10959157440 (.leaf 10941250320) (.leaf 11018847840)) (.node 11096445360 (.leaf 11070579520) .empty)) (.node 11240555040 (.node 11232241020 (.leaf 11174042880) .empty) (.node 11310979680 (.leaf 11307067200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 10863652800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 10438908480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 11536164640 (.node 11406835440 (.node 11370078720 (.leaf 11368036680) (.leaf 11373579360)) (.node 11494132650 (.leaf 11484432960) .empty)) (.node 11675442240 (.node 11667015360 (.leaf 11639628000) (.leaf 11672884080)) (.node 11739396240 (.leaf 11706140160) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 11890327680 (.node 11794823040 (.node 11782884960 (.leaf 11772652320) (.leaf 11786654880)) (.node 11886114240 (.leaf 11872420560) .empty)) (.node 12027615600 (.node 11997770400 (.leaf 11950018080) (.leaf 12001749760)) (.node 12105213120 (.leaf 12053481440) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 11756024280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 12338005680 (.node 12260408160 (.node 12238237440 (.leaf 12171725280) (.leaf 12242149920)) (.node 12299206920 (.leaf 12279807540) .empty)) (.node 12519066560 (.node 12425302890 (.leaf 12415603200) (.leaf 12454401960)) (.node 12604054320 (.leaf 12570798240) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 12821497920 (.node 12717825120 (.node 12687194520 (.leaf 12670566480) (.leaf 12714055200)) (.node 12817284480 (.leaf 12803590800) .empty)) (.node 12928940640 (.node 12881188320 (.leaf 12832689870) .empty) (.node 12958785840 (.leaf 12932920000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 12637310400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 12163411260 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 11348637300 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 13191578400 (.node 13134401280 (.node 13094581500 (.leaf 13036383360) (.leaf 13102895520)) (.node 13173320160 (.leaf 13169407680) .empty)) (.node 13356473130 (.node 13269175920 (.leaf 13230377160) (.leaf 13346773440)) (.node 13450236800 (.leaf 13392419040) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 13748454720 (.node 13618364760 (.node 13568480640 (.leaf 13535224560) (.leaf 13601736720)) (.node 13734761040 (.leaf 13645225440) .empty)) (.node 13860110880 (.node 13763860110 (.leaf 13752668160) (.leaf 13812358560)) (.node 13889956080 (.leaf 13864090240) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 13501968480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 14034065760 (.node 13967553600 (.node 13915821920 (.leaf 13909355460) (.leaf 13941687760)) (.node 14025751740 (.leaf 14019285280) .empty)) (.node 14122748640 (.node 14065571520 (.leaf 14045151120) (.leaf 14100577920)) (.node 14200346160 (.leaf 14161547400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 14549535000 (.node 14466394800 (.node 14381407040 (.leaf 14323589280) (.leaf 14433138720)) (.node 14499650880 (.leaf 14482147680) .empty)) (.node 14683838400 (.node 14679624960 (.leaf 14665931280) .empty) (.node 14704730040 (.leaf 14695030350) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 14277943680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 13901041440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 14872858000 (.node 14832211680 (.node 14795260480 (.leaf 14791281120) (.leaf 14821126320)) (.node 14846992160 (.leaf 14840525700) .empty)) (.node 14965236000 (.node 14950455520 (.leaf 14898723840) (.leaf 14956921980)) (.node 15006166560 (.leaf 14976321360) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 15254759520 (.node 15131516400 (.node 15053918880 (.leaf 15031748160) (.leaf 15092717640)) (.node 15247912680 (.leaf 15209113920) .empty)) (.node 15397565040 (.node 15364308960 (.leaf 15331052880) .empty) (.node 15430821120 (.leaf 15413317920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 15015120120 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 15726430720 (.node 15635900280 (.node 15615008640 (.leaf 15597101520) (.leaf 15626200590)) (.node 15722451360 (.leaf 15674699040) .empty)) (.node 15778162400 (.node 15763381920 (.leaf 15752296560) (.leaf 15771695940)) (.node 15829894080 (.leaf 15804028240) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 16033587570 (.node 15937336800 (.node 15896406240 (.leaf 15888092220) (.leaf 15907491600)) (.node 16023887880 (.leaf 15985089120) .empty)) (.node 16185929760 (.node 16179082920 (.leaf 16062686640) .empty) (.node 16295479200 (.leaf 16262223120) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 15881625760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 15480705240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 14743528800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 12984651680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 9777287520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 11 2 6052606560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (11 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 14898723840 =
      [0, 931170240, 931170240, 2327925600, 2327925600, 4655851200, 4655851200, 7449361920, 7449361920, 9311702400, 9311702400, 9777287520, 9777287520, 10242872640, 10242872640, 10242872640, 16295479200, 16295479200, 19554575040, 21882500640, 21882500640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 11 2 14898723840 = 6052606560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 11 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 11 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 11 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 11 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 11 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 11 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 11 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 11 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 11 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 11 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 11 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 11 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 11 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 11 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 11 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 11 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 11 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 11 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 11 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 11 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 11 2 20 phases = true := by
  decide +kernel

theorem exactSample_11_2 :
    ramseyMaxGap ((11 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((6052606560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 11 2 (by decide) 6052606560 14898723840 phases ?_ phasesBound witnessGap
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
