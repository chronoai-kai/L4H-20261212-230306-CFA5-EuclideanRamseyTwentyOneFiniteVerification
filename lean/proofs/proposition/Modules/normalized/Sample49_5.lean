import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 290990700 (.node 68468400 (.leaf 0) (.leaf 89535600)) (.node 387987600 (.leaf 342342000) (.leaf 436486050))) (.node 952333200 (.node 775975200 (.leaf 698377680) (.leaf 905304400)) (.node 1319157840 (.leaf 1163962800) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2396394000 (.node 2010481200 (.node 1899097200 (.leaf 1880247600) (.leaf 1939938000)) (.node 2198596400 (.leaf 2069267200) (.leaf 2327925600))) (.node 2764411650 (.node 2618916300 (.leaf 2417461200) (.leaf 2715913200)) (.node 3026303280 (.leaf 2909907000) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4208173200 (.node 3647083440 (.node 3280258800 (.leaf 3233230000) (.leaf 3491888400)) (.node 3957473520 (.leaf 3670959600) (.leaf 4190266080))) (.node 4655851200 (.node 4338406800 (.leaf 4267863600) (.leaf 4397192800)) (.node 4888643760 (.leaf 4724319600) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5608184400 (.node 5431826400 (.node 5237832600 (.leaf 5043838800) (.leaf 5354228880)) (.node 5561155600 (.leaf 5528823300) (.leaf 5574769200))) (.node 6078472400 (.node 5975009040 (.leaf 5819814000) (.leaf 5998885200)) (.node 6518191680 (.leaf 6285399120) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4946841900 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3103900800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7565758200 (.node 6983776800 (.node 6666332400 (.leaf 6595789200) (.leaf 6778371600)) (.node 7216569360 (.leaf 7052245200) (.leaf 7371764400))) (.node 7759752000 (.node 7711253550 (.leaf 7682154480) (.leaf 7724480400)) (.node 7889081200 (.leaf 7856748900) (.leaf 7902694800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8923714800 (.node 8406398000 (.node 8302934640 (.leaf 8147739600) (.leaf 8326810800)) (.node 8846117280 (.leaf 8613324720) (.leaf 8864024400))) (.node 9544494960 (.node 9106297200 (.leaf 8994258000) (.leaf 9311702400)) (.node 9893683800 (.leaf 9699690000) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7936110000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10654736400 (.node 10184674500 (.node 10052406000 (.leaf 10039179150) (.leaf 10087677600)) (.node 10475665200 (.leaf 10217006800) (.leaf 10630860240))) (.node 11174042880 (.node 10734323600 (.leaf 10708457760) (.leaf 10941250320)) (.node 11251640400 (.leaf 11191950000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12367104750 (.node 11872420560 (.node 11578366800 (.leaf 11434222800) (.leaf 11639628000)) (.node 12221609400 (.leaf 12027615600) (.leaf 12338005680))) (.node 12512600100 (.node 12415603200 (.leaf 12380331600) (.leaf 12445448400)) (.node 12803590800 (.leaf 12544932400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11322183600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10010080080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6536098800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13906292400 (.node 13488274800 (.node 13036383360 (.leaf 12982662000) (.leaf 13269175920)) (.node 13650109200 (.leaf 13579566000) (.leaf 13762148400))) (.node 14614199600 (.node 14200346160 (.leaf 13967553600) (.leaf 14549535000)) (.node 14695030350 (.leaf 14665931280) (.leaf 14708257200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15597101520 (.node 14937522600 (.node 14840525700 (.leaf 14773374000) (.leaf 14872858000)) (.node 15310587600 (.leaf 15131516400) (.leaf 15364308960))) (.node 16295479200 (.node 15907491600 (.leaf 15816200400) (.leaf 15978034800)) (.node 16644668040 (.leaf 16528271760) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14743528800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17265448200 (.node 17036182800 (.node 16993856880 (.leaf 16942125200) (.leaf 17022955950)) (.node 17101299600 (.leaf 17071454400) (.leaf 17168451300))) (.node 17692234560 (.node 17581964400 (.leaf 17459442000) (.leaf 17638513200)) (.node 18094330800 (.leaf 17925027120) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19364108400 (.node 18752734000 (.node 18305960400 (.leaf 18235417200) (.leaf 18623404800)) (.node 19205386200 (.leaf 18856197360) (.leaf 19270050800))) (.node 19593373800 (.node 19429225200 (.leaf 19399380000) (.leaf 19496376900)) (.node 19909890000 (.leaf 19787367600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18144126000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16877460600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21080659600 (.node 20422256400 (.node 20198178000 (.leaf 20020160160) (.leaf 20252952720)) (.node 20563342800 (.leaf 20472051600) (.leaf 20951330400))) (.node 21597976400 (.node 21219937200 (.leaf 21184122960) (.leaf 21533311800)) (.node 21727305600 (.leaf 21692034000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22750182000 (.node 22115293200 (.node 21921299400 (.leaf 21824302500) (.leaf 21969797850)) (.node 22526103600 (.leaf 22348085760) (.leaf 22580878320))) (.node 23512048560 (.node 23279256000 (.leaf 22891268400) (.leaf 23408585200)) (.node 23585562000 (.leaf 23547862800) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21757150800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24297723450 (.node 24085076400 (.node 24019959600 (.leaf 23925902000) (.leaf 24055231200)) (.node 24152228100 (.leaf 24132828720) (.leaf 24249225000))) (.node 25078107600 (.node 24676011360 (.leaf 24443218800) (.leaf 24854029200)) (.node 25219194000 (.leaf 25089864800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 26460754320 (.node 26253827600 (.node 25875788400 (.leaf 25839974160) (.leaf 25913487600)) (.node 26383156800 (.leaf 26347885200) (.leaf 26413002000))) (.node 26771144400 (.node 26577150600 (.leaf 26480153700) (.leaf 26625649050)) (.node 27003936960 (.leaf 26908081200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 25607181600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23861237400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19966438800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12958785840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 28167899760 (.node 27547119600 (.node 27406033200 (.leaf 27288461200) (.leaf 27417790400)) (.node 27935107200 (.leaf 27702314640) (.leaf 28051503480))) (.node 28675810800 (.node 28464181200 (.leaf 28203714000) (.leaf 28581753200)) (.node 28740927600 (.leaf 28711082400) (.leaf 28788679920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 29733958800 (.node 29236006800 (.node 28953574650 (.leaf 28905076200) (.leaf 29099070000)) (.node 29589159600 (.leaf 29331862560) (.leaf 29616386800))) (.node 30030240240 (.node 29875045200 (.leaf 29745716000) (.leaf 29994426000)) (.node 30495825360 (.leaf 30263032800) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 28808079300 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31426995600 (.node 31116605520 (.node 30909678800 (.leaf 30792106800) (.leaf 31039008000)) (.node 31233001800 (.leaf 31136004900) (.leaf 31281500250))) (.node 31917085200 (.node 31659788160 (.leaf 31563932400) (.leaf 31737385680)) (.node 32061884400 (.leaf 31944312400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 33237604400 (.node 32823750960 (.node 32358165840 (.leaf 32322351600) (.leaf 32590958400)) (.node 32978946000 (.leaf 32859565200) (.leaf 33120032400))) (.node 33560927400 (.node 33463930500 (.leaf 33444531120) (.leaf 33522128640)) (.node 33754921200 (.leaf 33617984400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 32202970800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 30531639600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 68208220080 (.node 67897830000 (.node 67768500800 (.leaf 67742634960) (.leaf 67827286800)) (.node 67957520400 (.leaf 67938670800) (.leaf 67975427520))) (.node 69061792800 (.node 68885434800 (.leaf 68673805200) (.leaf 68932463600)) (.node 69255786600 (.leaf 69139390320) (.leaf 69401281950))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 70070560560 (.node 69760170480 (.node 69546777300 (.leaf 69495426000) (.leaf 69748232400)) (.node 69943582800 (.leaf 69837768000) (.leaf 69967097200))) (.node 70303353120 (.node 70225755600 (.leaf 70155212400) (.leaf 70285446000)) (.node 71213360400 (.leaf 71001730800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 69449780400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 71971699800 (.node 71729207550 (.node 71583712200 (.leaf 71467315920) (.leaf 71614342800)) (.node 71823351600 (.leaf 71777706000) (.leaf 71874702900))) (.node 72271508400 (.node 72088096080 (.leaf 72076158000) (.leaf 72165693600)) (.node 72398486160 (.leaf 72295022800) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 73866870000 (.node 73541286000 (.node 72631278720 (.leaf 72613371600) (.leaf 73329656400)) (.node 73678845240 (.leaf 73588314800) (.leaf 73795241520))) (.node 74057133150 (.node 73911637800 (.leaf 73877403600) (.leaf 73942268400)) (.node 74151277200 (.leaf 74105631600) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 72553681200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71260389200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 67639171600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 74959204320 (.node 74493619200 (.node 74404083600 (.leaf 74299625400) (.leaf 74416021680)) (.node 74622948400 (.leaf 74599434000) (.leaf 74726411760))) (.node 75916240400 (.node 75786911200 (.leaf 75657582000) (.leaf 75869211600)) (.node 76194795600 (.leaf 76123167120) (.leaf 76205329200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 76950874000 (.node 76732009200 (.node 76530554100 (.leaf 76433557200) (.leaf 76627551000)) (.node 76821544800 (.leaf 76743947280) (.leaf 76927359600))) (.node 77617940400 (.node 77287129920 (.leaf 77054337360) (.leaf 77364727440)) (.node 78114836800 (.leaf 77985507600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 76239563400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 78955476600 (.node 78533254800 (.node 78451092720 (.leaf 78244166000) (.leaf 78522721200)) (.node 78761482800 (.leaf 78567489000) (.leaf 78858479700))) (.node 79149470400 (.node 79059934800 (.leaf 79003975050) (.leaf 79071872880)) (.node 79278799600 (.leaf 79255285200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80779018320 (.node 80313433200 (.node 79692653040 (.leaf 79615055520) (.leaf 79945866000)) (.node 80525062800 (.leaf 80442762400) (.leaf 80587306800))) (.node 81089408400 (.node 80861180400 (.leaf 80850646800) (.leaf 80895414600)) (.node 81283402200 (.leaf 81186405300) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79382262960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 78197137200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82124042000 (.node 81583210800 (.node 81399798480 (.leaf 81387860400) (.leaf 81477396000)) (.node 81710188560 (.leaf 81606725200) (.leaf 82020578640))) (.node 83178572400 (.node 82915232400 (.leaf 82641358800) (.leaf 83106943920)) (.node 83514330900 (.leaf 83417334000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 84451967600 (.node 83911136400 (.node 83659826250 (.leaf 83621538000) (.leaf 83805321600)) (.node 84038114160 (.leaf 83934650800) (.leaf 84348504240))) (.node 85434869520 (.node 85085680680 (.leaf 84969284400) (.leaf 85243158000)) (.node 85745259600 (.leaf 85506498000) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83611327800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 86676429840 (.node 86133247200 (.node 85949463600 (.leaf 85939253400) (.leaf 85987751850)) (.node 86262576400 (.leaf 86239062000) (.leaf 86366039760))) (.node 87834423600 (.node 87297210000 (.leaf 86779893200) (.leaf 87571083600)) (.node 88170182100 (.leaf 88073185200) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 90162349200 (.node 88590502000 (.node 88461172800 (.leaf 88315677450) (.leaf 88566987600)) (.node 89004355440 (.leaf 88693965360) (.leaf 89625135600))) (.node 90659769200 (.node 90556305840 (.leaf 90498107700) (.leaf 90595104600)) (.node 90789098400 (.leaf 90683283600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88267179000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85842256500 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81331900650 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 74202628500 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 27181954800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 5 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 0, 27935107200, 27935107200, 30263032800, 39574735200, 46558512000, 46558512000, 55870214400, 55870214400, 60526065600, 72165693600, 72165693600, 76821544800, 88461172800, 95444949600, 95444949600, 109412503200, 109412503200, 111740428800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 5 24443218800 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 5 20 phases = true := by
  decide +kernel

theorem exactSample_49_5 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 5 (by decide) 27935107200 24443218800 phases ?_ phasesBound witnessGap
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
