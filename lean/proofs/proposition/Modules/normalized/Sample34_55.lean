import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 268606800 (.node 166280400 (.leaf 0) (.leaf 232792560)) (.node 387987600 (.leaf 290990700) (.leaf 529074000))) (.node 931170240 (.node 665121600 (.leaf 646646000) (.leaf 831402000)) (.node 1008767760 (.leaf 997682400) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1745944200 (.node 1422621200 (.node 1375592400 (.leaf 1343034000) (.leaf 1396755360)) (.node 1629547920 (.leaf 1522105200) (.leaf 1662804000))) (.node 1939938000 (.node 1829084400 (.leaf 1784742960) (.leaf 1899097200)) (.node 2198596400 (.leaf 2036934900) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1330243200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2775603600 (.node 2560718160 (.node 2494206000 (.leaf 2327925600) (.leaf 2511709200)) (.node 2596532400 (.leaf 2586584000) (.leaf 2715913200))) (.node 2974571600 (.node 2856999600 (.leaf 2793510720) (.leaf 2909907000)) (.node 3103900800 (.leaf 3068629200) (.leaf 3159327600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3850030800 (.node 3658168800 (.node 3362559200 (.leaf 3259095840) (.leaf 3491888400)) (.node 3724680960 (.leaf 3703518000) (.leaf 3750546800))) (.node 4029102000 (.node 3957473520 (.leaf 3879876000) (.leaf 3990729600)) (.node 4267863600 (.leaf 4138534400) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3181498320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2222110800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5103529200 (.node 4655851200 (.node 4526522000 (.leaf 4364860500) (.leaf 4550036400)) (.node 4822131600 (.leaf 4733448720) (.leaf 4888643760))) (.node 5354228880 (.node 5237832600 (.leaf 5121436320) (.leaf 5302497200)) (.node 5431826400 (.leaf 5396554800) (.leaf 5487253200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6243073200 (.node 6078472400 (.node 5819814000 (.leaf 5587021440) (.leaf 6064858800)) (.node 6152374800 (.leaf 6110804700) (.leaf 6207801600))) (.node 6401795400 (.node 6318655200 (.leaf 6285399120) (.leaf 6357027600)) (.node 6651216000 (.leaf 6518191680) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5509423920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7449361920 (.node 7061374320 (.node 6877962000 (.leaf 6854447600) (.leaf 6983776800)) (.node 7316337600 (.leaf 7150057200) (.leaf 7431454800))) (.node 7682154480 (.node 7610526000 (.leaf 7565758200) (.leaf 7630422800)) (.node 7759752000 (.leaf 7724480400) (.leaf 7815178800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8665056400 (.node 8480300400 (.node 8147739600 (.leaf 7889081200) (.leaf 8458129680)) (.node 8570998800 (.leaf 8535727200) (.leaf 8613324720))) (.node 8864024400 (.node 8729721000 (.leaf 8684953200) (.leaf 8846117280)) (.node 9145422000 (.leaf 9078909840) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7856748900 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6677470800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4323290400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10052406000 (.node 9644263200 (.node 9417517200 (.leaf 9311702400) (.leaf 9441031600)) (.node 9976824000 (.leaf 9938451600) (.leaf 10010080080))) (.node 10184674500 (.node 10117522800 (.leaf 10087677600) (.leaf 10143104400)) (.node 10230620400 (.leaf 10217006800) (.leaf 10264035600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10992982000 (.node 10843232400 (.node 10786055280 (.leaf 10708457760) (.leaf 10808226000)) (.node 10898924400 (.leaf 10863652800) (.leaf 10941250320))) (.node 11251640400 (.node 11174042880 (.leaf 11057646600) (.leaf 11191950000)) (.node 11406835440 (.leaf 11380969600) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10475665200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12138469200 (.node 11768957200 (.node 11639628000 (.leaf 11562030480) (.leaf 11745442800)) (.node 11972188800 (.leaf 11930618700) (.leaf 12027615600))) (.node 12415603200 (.node 12304749600 (.leaf 12156944800) (.leaf 12338005680)) (.node 12544932400 (.leaf 12445448400) (.leaf 12570798240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13320907600 (.node 12969871200 (.node 12803590800 (.leaf 12637310400) (.leaf 12932920000)) (.node 13136151600 (.leaf 13036383360) (.leaf 13191578400))) (.node 13519875600 (.node 13438479600 (.leaf 13385572200) (.leaf 13501968480)) (.node 13698946800 (.leaf 13579566000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12591961200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11473347600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14433138720 (.node 14096882800 (.node 13967553600 (.leaf 13801273200) (.leaf 14073368400)) (.node 14355541200 (.leaf 14258544300) (.leaf 14396382000))) (.node 14665931280 (.node 14510736240 (.leaf 14466394800) (.leaf 14549535000)) (.node 14872858000 (.leaf 14773374000) (.leaf 14898723840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15519504000 (.node 15131516400 (.node 14965236000 (.leaf 14952445200) (.leaf 15008994000)) (.node 15297796800 (.leaf 15286711440) (.leaf 15364308960))) (.node 15766405200 (.node 15648833200 (.leaf 15630357600) (.leaf 15713497800)) (.node 15907491600 (.leaf 15778162400) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14919886800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16612923600 (.node 16205943600 (.node 16062686640 (.leaf 16026872400) (.leaf 16129198800)) (.node 16424808400 (.leaf 16295479200) (.leaf 16554137600))) (.node 16838661840 (.node 16761064320 (.leaf 16683466800) (.leaf 16794320400)) (.node 16993856880 (.leaf 16877460600) (.leaf 17071454400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17847429600 (.node 17459442000 (.node 17280370800 (.leaf 17247812400) (.leaf 17330112800)) (.node 17625722400 (.leaf 17614637040) (.leaf 17750432700))) (.node 18290844000 (.node 18094330800 (.leaf 17958283200) (.leaf 18235417200)) (.node 18457124400 (.leaf 18390612240) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 17226649440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 16004488500 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13734761040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9234104880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 19205386200 (.node 19011392400 (.node 18623404800 (.leaf 18562143600) (.leaf 18940849200)) (.node 19122246000 (.leaf 19088989920) (.leaf 19174755600))) (.node 19787367600 (.node 19554575040 (.leaf 19399380000) (.leaf 19608296400)) (.node 20175355200 (.leaf 20078358300) (.leaf 20369349000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 42031990000 (.node 20633886000 (.node 20563342800 (.leaf 20485745280) (.leaf 20618769600)) (.node 20861794800 (.leaf 20718537840) (.leaf 20951330400))) (.node 42368245920 (.node 42220105200 (.leaf 42161319200) (.leaf 42290648400)) (.node 42445843440 (.leaf 42401502000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 20452489200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43066623600 (.node 42833831040 (.node 42678636000 (.leaf 42601038480) (.leaf 42807965200)) (.node 42887552400 (.leaf 42854994000) (.leaf 42937294400))) (.node 43454611200 (.node 43232904000 (.leaf 43221818640) (.leaf 43299416160)) (.node 43565464800 (.leaf 43556713200) (.leaf 43701512400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 44169325200 (.node 43961979600 (.node 43898025600 (.leaf 43842598800) (.leaf 43939595700)) (.node 44064306000 (.leaf 43997793840) (.leaf 44141050800))) (.node 44696171520 (.node 44548030800 (.leaf 44230586400) (.leaf 44618574000)) (.node 44812567800 (.leaf 44729427600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 43713269600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 42484642200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46029438000 (.node 45685539900 (.node 45215478000 (.leaf 45161756640) (.leaf 45394549200)) (.node 45893390400 (.leaf 45782536800) (.leaf 45976530600))) (.node 46225951200 (.node 46092926880 (.leaf 46059670800) (.leaf 46170524400)) (.node 46325719440 (.leaf 46241067600) (.leaf 46468976400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47140493400 (.node 46891072800 (.node 46791304560 (.leaf 46648047600) (.leaf 46875956400)) (.node 47024097120 (.leaf 46946499600) (.leaf 47057353200))) (.node 48110462400 (.node 47431484100 (.leaf 47334487200) (.leaf 47722474800)) (.node 48335086800 (.leaf 48304456200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46558512000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49218998400 (.node 48653645040 (.node 48498450000 (.leaf 48420852480) (.leaf 48568993200)) (.node 48975973200 (.leaf 48886437600) (.leaf 49119230160))) (.node 49662412800 (.node 49415511600 (.leaf 49274425200) (.leaf 49551559200)) (.node 50050400400 (.leaf 49759409700) (.leaf 50229471600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 50955704800 (.node 50715522000 (.node 50632381800 (.leaf 50438388000) (.leaf 50671180560)) (.node 50826375600 (.leaf 50748778080) (.leaf 50896918800))) (.node 51447155760 (.node 51303898800 (.leaf 51214363200) (.leaf 51380643600)) (.node 51505353900 (.leaf 51482970000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 50283192960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48387596400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45006561600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 52145533440 (.node 51861009200 (.node 51731680000 (.leaf 51602350800) (.leaf 51743437200)) (.node 51888236400 (.leaf 51879484800) (.leaf 51990338400))) (.node 52500848400 (.node 52223130960 (.leaf 52212045600) (.leaf 52378326000)) (.node 52544606400 (.leaf 52507655200) (.leaf 52557397200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 53043447600 (.node 52766313600 (.node 52636984400 (.leaf 52611118560) (.leaf 52736468400)) (.node 52960307400 (.leaf 52843911120) (.leaf 52999106160))) (.node 53412959600 (.node 53154301200 (.leaf 53076703680) (.leaf 53224844400)) (.node 53542288800 (.leaf 53436474000) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52589955600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54188934800 (.node 53930276400 (.node 53810895600 (.leaf 53775081360) (.leaf 53833279500)) (.node 54071362800 (.leaf 54007873920) (.leaf 54124270200))) (.node 54551056560 (.node 54473459040 (.leaf 54373690800) (.leaf 54539971200)) (.node 54872532000 (.leaf 54706251600) (.leaf 54917881200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55371373200 (.node 55171836720 (.node 55064394000 (.leaf 54964910000) (.leaf 55094239200)) (.node 55288233000 (.leaf 55205092800) (.leaf 55352897600))) (.node 55764399600 (.node 55579223700 (.leaf 55482226800) (.leaf 55740885200)) (.node 55947811920 (.leaf 55870214400) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 54939044160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53708569200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 56452195800 (.node 56138821200 (.node 56103006960 (.leaf 56053998000) (.leaf 56128872800)) (.node 56317892400 (.leaf 56258202000) (.leaf 56335799520))) (.node 56646189600 (.node 56568592080 (.leaf 56516860400) (.leaf 56610918000)) (.node 56701616400 (.leaf 56666610000) (.leaf 56723787120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 57392319600 (.node 57245806800 (.node 57034177200 (.leaf 56904848000) (.leaf 57200457600)) (.node 57325167900 (.leaf 57292835600) (.leaf 57366738000))) (.node 57571390800 (.node 57499762320 (.leaf 57422164800) (.leaf 57533018400)) (.node 58068810800 (.leaf 57865579200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 56801384640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 58824889200 (.node 58430932560 (.node 58275737520 (.leaf 58198140000) (.leaf 58364420400)) (.node 58663725120 (.leaf 58645818000) (.leaf 58780121400))) (.node 58974115200 (.node 58896517680 (.leaf 58844786000) (.leaf 58938843600)) (.node 59051712720 (.leaf 59029542000) (.leaf 59129310240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59944084200 (.node 59750090400 (.node 59653093500 (.leaf 59620761200) (.leaf 59694663600)) (.node 59827687920 (.leaf 59785362000) (.leaf 59899316400))) (.node 60396736400 (.node 60193504800 (.leaf 60060480480) (.leaf 60219759600)) (.node 60526065600 (.leaf 60420250800) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 59362102800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 58092325200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56036494800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 51546924000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 18533869200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 55 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (55 * (maximumGapScale / 10) : ℕ) 47722474800 =
      [0, 0, 0, 11639628000, 11639628000, 18623404800, 18623404800, 37246809600, 37246809600, 44230586400, 44230586400, 58198140000, 58198140000, 62853991200, 62853991200, 65181916800, 65181916800, 67509842400, 67509842400, 74493619200, 74493619200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 55 47722474800 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 55 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 55 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 55 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 55 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 55 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 55 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 55 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 55 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 55 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 55 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 55 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 55 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 55 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 55 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 55 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 55 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 55 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 55 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 55 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 55 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 55 20 phases = true := by
  decide +kernel

theorem exactSample_34_55 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((55 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 55 (by decide) 18623404800 47722474800 phases ?_ phasesBound witnessGap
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
