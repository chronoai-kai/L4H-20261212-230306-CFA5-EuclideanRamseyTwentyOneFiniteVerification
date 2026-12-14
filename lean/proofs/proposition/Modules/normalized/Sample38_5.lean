import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 740703600 (.node 447678000 (.node 332560800 (.node 232792560 (.leaf 0) .empty) (.leaf 387987600)) (.node 581981400 (.leaf 465585120) (.leaf 626749200))) (.node 952333200 (.node 831402000 (.leaf 775975200) (.leaf 931170240)) (.node 1163962800 (.leaf 1027026000) (.leaf 1293292000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1995364800 (.node 1574773200 (.node 1474352880 (.leaf 1396755360) (.leaf 1551950400)) (.node 1745944200 (.leaf 1629547920) (.leaf 1829084400))) (.node 2198596400 (.node 2036934900 (.leaf 2010481200) (.leaf 2161645200)) (.node 2560718160 (.leaf 2327925600) (.leaf 2596532400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1330243200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3159327600 (.node 2909907000 (.node 2775603600 (.leaf 2715913200) (.leaf 2793510720)) (.node 3068629200 (.leaf 2954674800) (.leaf 3103900800))) (.node 3491888400 (.node 3259095840 (.leaf 3233230000) (.leaf 3280258800)) (.node 3658168800 (.leaf 3621217600) (.leaf 3724680960))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4364860500 (.node 4157010000 (.node 3902698800 (.leaf 3879876000) (.leaf 3957473520)) (.node 4323290400 (.leaf 4267863600) (.leaf 4338406800))) (.node 4655851200 (.node 4489570800 (.leaf 4450446000) (.leaf 4526522000)) (.node 4924458000 (.leaf 4888643760) (.leaf 5043838800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3802278480 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2660486400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5587021440 (.node 5396554800 (.node 5237832600 (.leaf 5121436320) (.leaf 5282600400)) (.node 5487253200 (.leaf 5431826400) (.leaf 5561155600))) (.node 6130204080 (.node 5986094400 (.leaf 5819814000) (.leaf 6052606560)) (.node 6230624400 (.leaf 6207801600) (.leaf 6285399120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6983776800 (.node 6666332400 (.node 6595789200 (.leaf 6484935600) (.leaf 6651216000)) (.node 6778371600 (.leaf 6692786100) (.leaf 6854447600))) (.node 7431454800 (.node 7252383600 (.leaf 7216569360) (.leaf 7371764400)) (.node 7565758200 (.leaf 7449361920) (.leaf 7648898400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6454702800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8535727200 (.node 7889081200 (.node 7759752000 (.leaf 7724480400) (.leaf 7815178800)) (.node 8147739600 (.leaf 7914947040) (.leaf 8314020000))) (.node 8812861200 (.node 8782628400 (.leaf 8613324720) (.leaf 8794385600)) (.node 8979141600 (.leaf 8923714800) (.leaf 8994258000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9699690000 (.node 9401238000 (.node 9182373200 (.leaf 9106297200) (.leaf 9311702400)) (.node 9580309200 (.leaf 9544494960) (.leaf 9654044400))) (.node 9976824000 (.node 9777287520 (.leaf 9759380400) (.leaf 9893683800)) (.node 10143104400 (.leaf 10052406000) (.leaf 10217006800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9020711700 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7682154480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5103529200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11251640400 (.node 10941250320 (.node 10766655900 (.node 10641945600 (.leaf 10475665200) .empty) (.leaf 10863652800)) (.node 11122311200 (.leaf 11110554000) (.leaf 11140786800))) (.node 11729163600 (.node 11434222800 (.leaf 11322183600) (.leaf 11639628000)) (.node 11908234800 (.leaf 11872420560) (.leaf 11981970000))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12380331600 (.node 12182810640 (.node 12105213120 (.leaf 12087306000) (.leaf 12138469200)) (.node 12304749600 (.leaf 12221609400) (.leaf 12338005680))) (.node 12803590800 (.node 12544932400 (.leaf 12471030000) (.leaf 12570798240)) (.node 13062249200 (.leaf 12969871200) (.leaf 13094581500))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12027615600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14057089200 (.node 13468712400 (.node 13438479600 (.leaf 13269175920) (.leaf 13450236800)) (.node 13708895200 (.leaf 13579566000) (.leaf 13967553600))) (.node 14433138720 (.node 14309895600 (.leaf 14236160400) (.leaf 14355541200)) (.node 14496627600 (.leaf 14466394800) (.leaf 14510736240))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15131516400 (.node 14798955600 (.node 14665931280 (.leaf 14632675200) (.leaf 14708257200)) (.node 14872858000 (.leaf 14857642800) (.leaf 14898723840))) (.node 15519504000 (.node 15390174800 (.leaf 15297796800) (.leaf 15422507100)) (.node 15766405200 (.leaf 15597101520) (.leaf 15796638000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14549535000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13191578400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16683466800 (.node 16385014800 (.node 16205943600 (.leaf 16036820800) (.leaf 16295479200)) (.node 16564086000 (.leaf 16528271760) (.leaf 16637821200))) (.node 16838661840 (.node 16794320400 (.leaf 16761064320) (.leaf 16824553200)) (.node 16960600800 (.leaf 16877460600) (.leaf 16993856880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17925027120 (.node 17459442000 (.node 17185568400 (.leaf 17126881200) (.leaf 17200783600)) (.node 17750432700 (.leaf 17718100400) (.leaf 17847429600))) (.node 18124563600 (.node 18080222160 (.leaf 18041423400) (.leaf 18094330800)) (.node 18235417200 (.leaf 18157819680) (.leaf 18364746400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17036182800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19166587440 (.node 19011392400 (.node 18712940400 (.leaf 18623404800) (.leaf 18892011600)) (.node 19122246000 (.leaf 19088989920) (.leaf 19152478800))) (.node 19364108400 (.node 19288526400 (.leaf 19205386200) (.leaf 19321782480)) (.node 19513494000 (.leaf 19399380000) (.leaf 19528709200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20408147760 (.node 20175355200 (.node 20061241200 (.leaf 20046026000) (.leaf 20078358300)) (.node 20286208800 (.leaf 20252952720) (.leaf 20369349000))) (.node 20563342800 (.node 20452489200 (.leaf 20422256400) (.leaf 20485745280)) (.node 20951330400 (.leaf 20861794800) (.leaf 42031990000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19787367600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18533869200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15907491600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10242872640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 42678636000 (.node 42484642200 (.node 42235221600 (.node 42220105200 (.leaf 42193651500) .empty) (.leaf 42401502000)) (.node 42601038480 (.leaf 42549306800) (.leaf 42655813200))) (.node 43066623600 (.node 42833831040 (.leaf 42756233520) (.leaf 42937294400)) (.node 43203560400 (.leaf 43195952800) (.leaf 43278253200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 43842598800 (.node 43489882800 (.node 43424766000 (.leaf 43399184400) (.leaf 43454611200)) (.node 43648605000 (.leaf 43603837200) (.leaf 43782908400))) (.node 44230586400 (.node 43939595700 (.leaf 43898025600) (.leaf 43997793840)) (.node 44396866800 (.leaf 44359915600) (.leaf 44548030800))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 43299416160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 45394549200 (.node 44928964080 (.node 44812567800 (.leaf 44696171520) (.leaf 44877232400)) (.node 45084159120 (.leaf 45006561600) (.leaf 45161756640))) (.node 45606178800 (.node 45531486000 (.leaf 45523878400) (.leaf 45560829600)) (.node 45727110000 (.leaf 45627341760) (.leaf 45752691600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 46325719440 (.node 46110834000 (.node 45976530600 (.leaf 45931762800) (.leaf 46079233200)) (.node 46225951200 (.leaf 46170524400) (.leaf 46267521300))) (.node 46724792400 (.node 46664326800 (.leaf 46558512000) (.leaf 46687841200)) (.node 46891072800 (.leaf 46875956400) (.leaf 47024097120))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 45782536800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 44563147200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 47851804000 (.node 47412084720 (.node 47256889680 (.leaf 47205158000) (.leaf 47334487200)) (.node 47567279760 (.leaf 47489682240) (.leaf 47722474800))) (.node 47955267360 (.node 47888755200 (.leaf 47859411600) (.leaf 47934104400)) (.node 48080617200 (.leaf 48055035600) (.leaf 48110462400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 49015766800 (.node 48595446900 (.node 48498450000 (.leaf 48407158800) (.leaf 48553876800)) (.node 48886437600 (.leaf 48653645040) (.leaf 48992252400))) (.node 49468419000 (.node 49203882000 (.leaf 49052718000) (.leaf 49352022720)) (.node 49662412800 (.leaf 49533083600) (.leaf 49817607840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 48259688400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50438388000 (.node 50262030000 (.node 50216680800 (.leaf 50050400400) (.leaf 50229471600)) (.node 50382961200 (.leaf 50283192960) (.leaf 50408542800))) (.node 50881802400 (.node 50735084400 (.leaf 50587614000) (.leaf 50826375600)) (.node 50981570640 (.leaf 50923372500) (.leaf 51214363200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 51879484800 (.node 51531807600 (.node 51343692400 (.leaf 51320178000) (.leaf 51380643600)) (.node 51796344600 (.leaf 51679948320) (.leaf 51861009200))) (.node 52223130960 (.node 51990338400 (.leaf 51912740880) (.leaf 52145533440)) (.node 52544606400 (.leaf 52378326000) (.leaf 52557397200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51282831600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49895205360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 47140493400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 53251298100 (.node 53024972000 (.node 52766313600 (.node 52736468400 (.leaf 52710886800) .empty) (.leaf 52915539600)) (.node 53154301200 (.leaf 53063010000) (.leaf 53209728000))) (.node 53610757200 (.node 53464691280 (.leaf 53309496240) (.leaf 53542288800)) (.node 53671618000 (.leaf 53648103600) (.leaf 53708569200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 54885322800 (.node 54473459040 (.node 54188934800 (.leaf 54124270200) (.leaf 54207410400)) (.node 54706251600 (.leaf 54551056560) (.leaf 54872532000))) (.node 55064394000 (.node 54997242300 (.leaf 54917881200) (.leaf 55038812400)) (.node 55352897600 (.leaf 55094239200) (.leaf 55482226800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 54007873920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 56452195800 (.node 55976029200 (.node 55870214400 (.leaf 55792616880) (.leaf 55938682800)) (.node 56036494800 (.leaf 55999543600) (.leaf 56335799520))) (.node 56801384640 (.node 56516860400 (.leaf 56486430000) (.leaf 56535336000)) (.node 57034177200 (.leaf 56878982160) (.leaf 57200457600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 57965347440 (.node 57422164800 (.node 57325167900 (.leaf 57245806800) (.leaf 57392319600)) (.node 57810152400 (.leaf 57680823200) (.leaf 57939481600))) (.node 58303954800 (.node 58198140000 (.leaf 58120542480) (.leaf 58266608400)) (.node 58364420400 (.leaf 58327469200) (.leaf 58663725120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 57213248400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 55637421840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 59541174000 (.node 59129310240 (.node 58844786000 (.leaf 58814355600) (.leaf 58863261600)) (.node 59362102800 (.leaf 59206907760) (.leaf 59528383200))) (.node 59750090400 (.node 59653093500 (.leaf 59573732400) (.leaf 59720245200)) (.node 60267407200 (.leaf 60138078000) (.leaf 60293273040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 61172711600 (.node 60758858160 (.node 60631880400 (.leaf 60526065600) (.leaf 60692346000)) (.node 61108047000 (.leaf 60991650720) (.leaf 61142281200))) (.node 61981019100 (.node 61690028400 (.leaf 61191187200) (.leaf 61869099600)) (.node 62207345200 (.leaf 62078016000) (.leaf 62272009800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 60448468080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 62959806000 (.node 62687710800 (.node 62595332800 (.leaf 62466003600) (.leaf 62621198640)) (.node 62776393680 (.leaf 62748176400) (.leaf 62853991200))) (.node 63435972600 (.node 63241978800 (.leaf 63020271600) (.leaf 63319576320)) (.node 63500637200 (.leaf 63470206800) (.leaf 63519112800))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 64599935400 (.node 64308944700 (.node 64017954000 (.leaf 63838882800) (.leaf 64197025200)) (.node 64516795200 (.leaf 64405941600) (.leaf 64535270800))) (.node 65015636400 (.node 64793929200 (.leaf 64716331680) (.leaf 64949124240)) (.node 65104319280 (.leaf 65076102000) (.leaf 65181916800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 63629966400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 62388406080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 58780121400 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 52589955600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 42068941200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 38 5 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 16295479200 =
      [0, 4655851200, 4655851200, 5819814000, 5819814000, 24443218800, 24443218800, 29099070000, 33754921200, 33754921200, 37246809600, 37246809600, 51214363200, 60526065600, 60526065600, 66345879600, 66345879600, 71001730800, 74493619200, 74493619200, 79149470400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 5 16295479200 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 38 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 38 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 38 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 38 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 38 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 38 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 38 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 38 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 38 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 38 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 38 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 38 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 38 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 38 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 38 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 38 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 38 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 38 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 38 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 38 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 38 5 20 phases = true := by
  decide +kernel

theorem exactSample_38_5 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 38 5 (by decide) 18623404800 16295479200 phases ?_ phasesBound witnessGap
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
