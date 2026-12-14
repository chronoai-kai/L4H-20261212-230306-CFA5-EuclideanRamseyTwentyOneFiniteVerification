import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 447678000 (.node 342342000 (.node 258658400 (.leaf 232792560) .empty) (.leaf 387987600)) (.node 969969000 (.leaf 905304400) (.leaf 1008767760))) (.node 1862340480 (.node 1810608800 (.node 1496523600 (.leaf 1454953500) .empty) (.leaf 1829084400)) (.node 2036934900 (.leaf 1939938000) (.leaf 2161645200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 2715913200 (.node 2521919400 (.node 2457254800 (.leaf 2417461200) .empty) (.leaf 2560718160)) (.node 3259095840 (.leaf 2764411650) (.leaf 3280258800))) (.node 3990729600 (.node 3824449200 (.leaf 3765762000) (.leaf 3957473520)) (.node 4073869800 (.leaf 4009205200) (.leaf 4112668560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2222110800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5383327950 (.node 4387244400 (.node 4323290400 (.node 4267863600 (.leaf 4176572400) .empty) (.leaf 4338406800)) (.node 4888643760 (.leaf 4655851200) (.leaf 5103529200))) (.node 5625820200 (.node 5452246800 (.leaf 5396554800) (.leaf 5561155600)) (.node 5819814000 (.leaf 5664618960) (.leaf 6110804700))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6817496400 (.node 6357027600 (.node 6309903600 (.node 6285399120 (.leaf 6207801600) .empty) (.leaf 6337130800)) (.node 6484935600 (.leaf 6454702800) (.leaf 6692786100))) (.node 7177770600 (.node 7073312400 (.leaf 7061374320) (.leaf 7113106000)) (.node 7759752000 (.leaf 7216569360) (.leaf 7889081200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6152374800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4157010000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8979141600 (.node 8613324720 (.node 8326810800 (.node 8010802800 (.leaf 7936110000) .empty) (.leaf 8421613200)) (.node 8729721000 (.leaf 8665056400) (.leaf 8812861200))) (.node 9441031600 (.node 9145422000 (.node 9043095600 (.leaf 8994258000) .empty) (.leaf 9311702400)) (.node 10010080080 (.leaf 9544494960) (.leaf 10039179150))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11348637300 (.node 10941250320 (.node 10281671400 (.node 10217006800 (.leaf 10165275120) .empty) (.leaf 10863652800)) (.node 11110554000 (.leaf 11012878800) (.leaf 11140786800))) (.node 11805908400 (.node 11717225520 (.leaf 11473347600) (.leaf 11768957200)) (.node 11872420560 (.leaf 11845033200) (.leaf 11930618700))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10052406000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13320907600 (.node 12658095450 (.node 12415603200 (.node 12338005680 (.leaf 12255843600) .empty) (.leaf 12570798240)) (.node 12982662000 (.leaf 12681068400) (.leaf 13269175920))) (.node 13801273200 (.node 13538725200 (.leaf 13385572200) (.leaf 13634992800)) (.node 14133834000 (.leaf 13967553600) (.leaf 14549535000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15668730000 (.node 14952445200 (.node 14821126320 (.node 14708257200 (.leaf 14665931280) .empty) (.leaf 14872858000)) (.node 15519504000 (.leaf 15277011750) (.leaf 15597101520))) (.node 16090074000 (.node 15796638000 (.leaf 15766405200) (.leaf 16004488500)) (.node 16166150000 (.leaf 16129198800) (.leaf 16217881680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14614199600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12168702000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7914947040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17638513200 (.node 16824553200 (.node 16586469900 (.node 16500884400 (.leaf 16461759600) .empty) (.leaf 16794320400)) (.node 16993856880 (.leaf 16922228400) (.leaf 17071454400))) (.node 17925027120 (.node 17808630840 (.node 17769832080 (.leaf 17718100400) .empty) (.leaf 17882701200)) (.node 18789685200 (.leaf 18623404800) (.leaf 18892011600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20020160160 (.node 19608296400 (.node 19270050800 (.node 19205386200 (.leaf 18955965600) .empty) (.leaf 19321782480)) (.node 19924304400 (.leaf 19909890000) (.leaf 19932862950))) (.node 20718537840 (.node 20335114800 (.leaf 20175355200) (.leaf 20422256400)) (.node 20767546800 (.leaf 20757336600) (.leaf 20785050000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18940849200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21727305600 (.node 21480404400 (.node 21242321100 (.node 21117610800 (.leaf 20873732880) .empty) (.leaf 21450171600)) (.node 21597976400 (.leaf 21578079600) (.leaf 21649708080))) (.node 22425683280 (.node 22309287000 (.leaf 21782732400) (.leaf 22373951600)) (.node 22551779250 (.leaf 22538552400) (.leaf 22580878320))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23925902000 (.node 23596700400 (.node 23445536400 (.node 23279256000 (.leaf 23149926800) .empty) (.leaf 23547862800)) (.node 23778097200 (.leaf 23611816800) (.leaf 23861237400))) (.node 24443218800 (.node 23977633680 (.leaf 23944377600) (.leaf 24169345200)) (.node 24654848400 (.leaf 24580155600) (.leaf 24676011360))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23046463440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20822001200 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26072766720 (.node 25477852400 (.node 25374389040 (.node 25219194000 (.leaf 24831206400) .empty) (.leaf 25413187800)) (.node 25773462000 (.leaf 25517646000) (.leaf 25898172300))) (.node 26383156800 (.node 26233930800 (.leaf 26106022800) (.leaf 26305559280)) (.node 26480153700 (.leaf 26438583600) (.leaf 26771144400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27935107200 (.node 27207630450 (.node 27138711600 (.node 27029802800 (.leaf 26965138200) .empty) (.leaf 27194403600)) (.node 27547119600 (.leaf 27487429200) (.leaf 27702314640))) (.node 28252551600 (.node 28003575600 (.leaf 27996368400) (.leaf 28203714000)) (.node 28414386000 (.leaf 28323094800) (.leaf 28433948400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26926339440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29331862560 (.node 28766509200 (.node 28600228800 (.node 28581753200 (.leaf 28517088600) .empty) (.leaf 28633484880)) (.node 29228399200 (.leaf 29099070000) (.leaf 29310699600))) (.node 30030240240 (.node 29826546750 (.leaf 29457212400) (.leaf 29875045200)) (.node 30133703600 (.leaf 30069039000) (.leaf 30173497200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31543391880 (.node 30780349600 (.node 30728617920 (.node 30651020400 (.leaf 30554023500) .empty) (.leaf 30761874000)) (.node 31136004900 (.leaf 31094434800) (.leaf 31426995600))) (.node 32143280400 (.node 31620989400 (.leaf 31582190640) (.leaf 31685654000)) (.node 32248616400 (.leaf 32202970800) (.leaf 32332300000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30368847600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28478289840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24701877200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16424808400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33588640800 (.node 33134141040 (.node 32908402800 (.node 32659426800 (.leaf 32445463050) .empty) (.leaf 32978946000)) (.node 33256080000 (.leaf 33172939800) (.leaf 33422360400))) (.node 34530896400 (.node 34113063600 (.node 33966550800 (.leaf 33754921200) .empty) (.leaf 34367533200)) (.node 35024698800 (.leaf 34686091440) (.leaf 35225190000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36781224480 (.node 36082846800 (.node 35750286000 (.node 35417725200 (.leaf 35384469120) .empty) (.leaf 35791856100)) (.node 36415407600 (.leaf 36373837500) (.leaf 36493657200))) (.node 37101314250 (.node 36858822000 (.leaf 36799131600) (.leaf 37014017040)) (.node 37479602160 (.leaf 37140994800) (.leaf 37634797200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35306871600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 77468190800 (.node 77138989200 (.node 38410772400 (.node 38244492000 (.leaf 38052630000) .empty) (.leaf 76890013200)) (.node 77364727440 (.leaf 77209532400) (.leaf 77403526200))) (.node 77740462800 (.node 77519922480 (.leaf 77486666400) (.leaf 77652946800)) (.node 77985507600 (.leaf 77819227200) (.leaf 78114836800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 79255285200 (.node 78761482800 (.node 78598119600 (.node 78343650000 (.leaf 78218300160) .empty) (.leaf 78712984350)) (.node 78955476600 (.leaf 78916677840) (.leaf 79059934800))) (.node 79980872400 (.node 79615055520 (.leaf 79537458000) (.leaf 79648311600)) (.node 80313433200 (.leaf 80022442500) (.leaf 80604423900))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 78197137200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37828791000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 81710188560 (.node 81135054000 (.node 81029718000 (.node 81011810880 (.leaf 80724243600) .empty) (.leaf 81089408400)) (.node 81331900650 (.leaf 81244603440) (.leaf 81371581200))) (.node 82475078400 (.node 82283216400 (.node 82059377400 (.leaf 81865383600) .empty) (.leaf 82308798000)) (.node 82807639200 (.leaf 82641358800) (.leaf 82852988400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 84636723600 (.node 83950816950 (.node 83572529040 (.node 83417334000 (.leaf 83223340200) .empty) (.leaf 83911136400)) (.node 84270906720 (.leaf 84193309200) (.leaf 84558474000))) (.node 85301845200 (.node 84969284400 (.leaf 84678293700) (.leaf 85260275100)) (.node 85745259600 (.leaf 85667662080) (.leaf 85826941200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 82999501200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87879191400 (.node 87085580400 (.node 86521234800 (.node 86482436040 (.leaf 86366039760) .empty) (.leaf 86939067600)) (.node 87463490400 (.leaf 87297210000) (.leaf 87629770800))) (.node 88803514800 (.node 88606668150 (.leaf 88073185200) (.leaf 88693965360)) (.node 88908850800 (.leaf 88849160400) (.leaf 89214325200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90683283600 (.node 90271781600 (.node 89916126300 (.node 89625135600 (.leaf 89469940560) .empty) (.leaf 89957696400)) (.node 90323513280 (.leaf 90290257200) (.leaf 90401110800))) (.node 91021890960 (.node 90918427600 (.leaf 90878634000) (.leaf 90983092200)) (.node 91225584450 (.leaf 91177086000) (.leaf 91594918800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 89431141800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 86027432400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 80645994000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92470378000 (.node 92198106000 (.node 91953061200 (.node 91823732000 (.leaf 91741431600) .empty) (.leaf 92119341600)) (.node 92418646320 (.leaf 92285622000) (.leaf 92451902400))) (.node 92729036400 (.node 92618182800 (.node 92573841360 (.leaf 92535042600) .empty) (.leaf 92637745200)) (.node 92848417200 (.leaf 92799579600) (.leaf 93048555600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 94125791760 (.node 93564702000 (.node 93375682400 (.node 93349816560 (.leaf 93117024000) .empty) (.leaf 93505011600)) (.node 94022328400 (.leaf 93857727600) (.leaf 94086993000))) (.node 94746571920 (.node 94571977500 (.leaf 94280986800) (.leaf 94613547600)) (.node 94979364480 (.leaf 94946108400) (.leaf 95056962000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 93055762800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 96220924800 (.node 95638943400 (.node 95534485200 (.node 95339134800 (.leaf 95278669200) .empty) (.leaf 95574278800)) (.node 95832937200 (.leaf 95677742160) (.leaf 95881435650))) (.node 96882786000 (.node 96397282800 (.leaf 96376119840) (.leaf 96608912400)) (.node 97107753600 (.leaf 97074497520) (.leaf 97126229200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 97902204400 (.node 97440314400 (.node 97293596400 (.node 97274034000 (.leaf 97229692560) .empty) (.leaf 97384887600)) (.node 97504268400 (.leaf 97455430800) (.leaf 97772875200))) (.node 98626447920 (.node 98500351950 (.leaf 98005667760) (.leaf 98513578800)) (.node 98742844200 (.leaf 98678179600) (.leaf 98936838000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 97190893800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 95153958900 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 99809810100 (.node 99454154800 (.node 99402423120 (.node 99324825600 (.leaf 99269398800) .empty) (.leaf 99426927600)) (.node 99571726800 (.leaf 99474051600) (.leaf 99601959600))) (.node 100217197080 (.node 100178398320 (.leaf 99934520400) (.leaf 100190336400)) (.node 100267081200 (.leaf 100230130000) (.leaf 100284584400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 101730348720 (.node 101031971040 (.node 100876776000 (.node 100717016400 (.leaf 100333593360) .empty) (.leaf 101006105200)) (.node 101127826800 (.leaf 101119268250) (.leaf 101443834800))) (.node 102096165600 (.node 101846745000 (.leaf 101782080400) (.leaf 101929885200)) (.node 102160119600 (.leaf 102111282000) (.leaf 102262446000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 100294794600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 104227578000 (.node 103413618000 (.node 103282299120 (.node 103169430000 (.leaf 103127104080) .empty) (.leaf 103334030800)) (.node 104058274320 (.leaf 103980676800) (.leaf 104129902800))) (.node 104834249520 (.node 104465661300 (.leaf 104257810800) (.leaf 104590371600)) (.node 104922932400 (.leaf 104885981200) (.leaf 104962057200))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 106179273200 (.node 105532627200 (.node 105372867600 (.node 105285726000 (.leaf 105047642700) .empty) (.leaf 105455029680)) (.node 105775119450 (.leaf 105687822240) (.leaf 106099686000))) (.node 106502596200 (.node 106386199920 (.leaf 106343874000) (.leaf 106437931600)) (.node 106918297200 (.leaf 106655749200) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104989444560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 102428726400 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 99227828700 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91720268640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32358165840 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 59 95 30728617920) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 81244603440 =
      [0, 1396755360, 2327925600, 7914947040, 13501968480, 21882500640, 23744841120, 25141596480, 33987713760, 43299416160, 56335799520, 87064417440, 87064417440, 89857928160, 98238460320, 104756652000, 106618992480, 123380056800, 132226174080, 133157344320, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 95 81244603440 = 30728617920 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 59 95 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 59 95 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 59 95 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 59 95 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 59 95 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 59 95 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 59 95 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 59 95 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 59 95 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 59 95 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 59 95 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 59 95 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 59 95 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 59 95 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 59 95 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 59 95 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 59 95 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 59 95 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 59 95 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 59 95 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 59 95 20 phases = true := by
  decide +kernel

theorem exactSample_59_95 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((30728617920 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 59 95 (by decide) 30728617920 81244603440 phases ?_ phasesBound witnessGap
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
