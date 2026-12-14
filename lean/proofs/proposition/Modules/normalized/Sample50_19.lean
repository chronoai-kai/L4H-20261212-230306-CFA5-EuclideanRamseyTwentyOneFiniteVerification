import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1060499440 (.node 407386980 (.node 232792560 (.node 166280400 (.leaf 123243120) .empty) (.leaf 387987600)) (.node 613725840 (.leaf 543182640) (.leaf 972251280))) (.node 1727565840 (.node 1319157840 (.node 1230474960 (.leaf 1163962800) .empty) (.leaf 1396755360)) (.node 1862340480 (.leaf 1733011280) (.leaf 1928852640))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2968105140 (.node 2349088560 (.node 2294669520 (.node 2250328080 (.leaf 2069267200) .empty) (.leaf 2327925600)) (.node 2460949920 (.leaf 2405523120) (.leaf 2560718160))) (.node 3103900800 (.node 2993047200 (.leaf 2971528560) (.leaf 3078034960)) (.node 3491888400 (.leaf 3414290880) (.leaf 3525144480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1978736760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4655851200 (.node 4253754960 (.node 4084451280 (.node 4057241760 (.leaf 3957473520) .empty) (.leaf 4190266080)) (.node 4539454920 (.leaf 4448924480) (.leaf 4589339040))) (.node 5121436320 (.node 4811046240 (.leaf 4755619440) (.leaf 4970805840)) (.node 5147302160 (.leaf 5133688560) (.leaf 5175157680))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6110804700 (.node 5819814000 (.node 5604928560 (.node 5497485840 (.leaf 5390043120) .empty) (.leaf 5712371280)) (.node 5975009040 (.leaf 5927256720) (.leaf 5989117680))) (.node 6750984240 (.node 6492325840 (.leaf 6156069920) (.leaf 6518191680)) (.node 6884008560 (.leaf 6828581760) (.leaf 6906179280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5282600400 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3691424880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7837349520 (.node 7555176720 (.node 7164837680 (.node 7100173080 (.leaf 6983776800) .empty) (.leaf 7449361920)) (.node 7724480400 (.leaf 7682154480) (.leaf 7819091280))) (.node 7992544560 (.node 7914947040 (.leaf 7853685840) (.leaf 7948203120)) (.node 8264135880 (.leaf 8147739600) (.leaf 8535727200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9906616720 (.node 9389299920 (.node 9253504260 (.node 9234104880 (.leaf 9078909840) .empty) (.leaf 9290539440)) (.node 9710775360 (.leaf 9459843120) (.leaf 9818368560))) (.node 10475665200 (.node 10165275120 (.leaf 10076592240) (.leaf 10242872640)) (.node 10708457760 (.leaf 10579128560) (.leaf 10774969920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9012397680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11817645840 (.node 11259808560 (.node 11195205840 (.node 11096445360 (.leaf 10915384480) .empty) (.leaf 11251640400)) (.node 11406835440 (.leaf 11307067200) (.leaf 11814222420))) (.node 12260408160 (.node 11924152240 (.leaf 11839164480) (.leaf 11950018080)) (.node 12371261760 (.leaf 12338005680) (.leaf 12537542160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13657163520 (.node 13385572200 (.node 12930568560 (.node 12903359040 (.leaf 12803590800) .empty) (.leaf 13036383360)) (.node 13579566000 (.leaf 13501968480) (.leaf 13601736720))) (.node 13993419440 (.node 13967553600 (.leaf 13816923120) (.leaf 13979805840)) (.node 14236160400 (.leaf 14128717680) (.leaf 14343603120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12622529920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10824854040 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6970083120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15338443120 (.node 14835234960 (.node 14773374000 (.node 14665931280 (.leaf 14558488560) .empty) (.leaf 14821126320)) (.node 14956921980 (.leaf 14880816720) (.leaf 15002187200))) (.node 15730125840 (.node 15597101520 (.leaf 15364308960) (.leaf 15674699040)) (.node 15829894080 (.leaf 15752296560) (.leaf 15946290360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16838661840 (.node 16665208560 (.node 16528271760 (.node 16401294000 (.leaf 16295479200) .empty) (.leaf 16570597680)) (.node 16761064320 (.leaf 16683466800) (.leaf 16794320400))) (.node 17517640140 (.node 17381844480 (.leaf 16993856880) (.leaf 17385928560)) (.node 17925027120 (.leaf 17858514960) (.leaf 18024795360))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16010954960 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 18922709520 (.node 18556892640 (.node 18305960400 (.node 18235417200 (.leaf 18136656720) .empty) (.leaf 18507008520)) (.node 18664485840 (.leaf 18623404800) (.leaf 18752734000))) (.node 19554575040 (.node 19088989920 (.leaf 19011392400) (.leaf 19425245840)) (.node 19670971320 (.leaf 19621087200) (.leaf 19872019440))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20685281760 (.node 20252952720 (.node 20105925840 (.node 20097757680 (.leaf 20041323120) .empty) (.leaf 20153184480)) (.node 20660339700 (.leaf 20319464880) (.leaf 20663763120))) (.node 21339318000 (.node 21184122960 (.leaf 20796135360) (.leaf 21217379040)) (.node 21468647200 (.leaf 21383659440) (.leaf 21512771280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19942562640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18080222160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22813670880 (.node 22348085760 (.node 22115293200 (.node 21882500640 (.leaf 21776685840) .empty) (.leaf 22231689480)) (.node 22447854000 (.leaf 22425683280) (.leaf 22503280800))) (.node 23297163120 (.node 23082277680 (.leaf 22839536720) (.leaf 23189720400)) (.node 23512048560 (.leaf 23404605840) (.leaf 23619491280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24598413840 (.node 24210426240 (.node 23848304480 (.node 23834376720 (.leaf 23803039260) .empty) (.leaf 24184560400)) (.node 24520816320 (.leaf 24443218800) (.leaf 24576243120))) (.node 25141596480 (.node 24792407640 (.leaf 24676011360) (.leaf 24857072240)) (.node 25374389040 (.leaf 25247411280) (.leaf 25416714960))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23726934000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26338815360 (.node 25684779120 (.node 25607181600 (.node 25555449920 (.leaf 25529584080) .empty) (.leaf 25640437680)) (.node 26227961760 (.leaf 25839974160) (.leaf 26232045840))) (.node 26870912640 (.node 26704632240 (.leaf 26363757420) (.leaf 26771144400)) (.node 26982774000 (.leaf 26926339440) (.leaf 27081534480))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 56723787120 (.node 27598851280 (.node 27469522080 (.node 27403009920 (.leaf 27353125800) .empty) (.leaf 27510603120)) (.node 56180604480 (.leaf 27935107200) (.leaf 56452195800))) (.node 56878982160 (.node 56801384640 (.leaf 56768128560) (.leaf 56862645840)) (.node 57034177200 (.leaf 56991851280) (.leaf 57161154960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27152077680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25511325840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21649708080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14451045840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 58605526980 (.node 57832323120 (.node 57746248560 (.node 57616158600 (.leaf 57551494000) .empty) (.leaf 57810152400)) (.node 57965347440 (.leaf 57887749920) (.leaf 58224005840))) (.node 59111403120 (.node 58896517680 (.node 58741322640 (.leaf 58727214000) .empty) (.leaf 59003960400)) (.node 59326288560 (.leaf 59218845840) (.leaf 59433731280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 60267407200 (.node 60060480480 (.node 59745525840 (.node 59648616720 (.leaf 59594895360) .empty) (.leaf 59960712240)) (.node 60138078000 (.leaf 60126992640) (.leaf 60176876760))) (.node 60462576720 (.node 60293273040 (.leaf 60268768560) (.leaf 60448468080)) (.node 60631880400 (.leaf 60526065600) (.leaf 60659089920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59541174000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 62155613520 (.node 61612430880 (.node 61224443280 (.node 61191187200 (.leaf 61166245140) .empty) (.leaf 61302040800)) (.node 61723284480 (.leaf 61638296720) (.leaf 61744803120))) (.node 62367243120 (.node 62255381760 (.leaf 62197939440) (.leaf 62310808560)) (.node 62421662160 (.leaf 62388406080) (.leaf 62593811280))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 63485856720 (.node 62988765840 (.node 62853991200 (.node 62787479040 (.leaf 62737594920) .empty) (.leaf 62983320400)) (.node 63319576320 (.leaf 63009186240) (.leaf 63397173840))) (.node 64173149040 (.node 63655832240 (.leaf 63552368880) (.leaf 64102605840)) (.node 64328344080 (.leaf 64308944700) (.leaf 64354209920))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 62647064480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 60758858160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 65647501920 (.node 65181916800 (.node 64716331680 (.node 64593088560 (.leaf 64550051280) .empty) (.leaf 65026721760)) (.node 65569904400 (.leaf 65298313080) (.leaf 65614245840))) (.node 66113087040 (.node 65837968560 (.leaf 65725099440) (.leaf 65880294480)) (.node 66397611280 (.leaf 66394888560) (.leaf 66462275880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 67850077680 (.node 67451644260 (.node 66811464720 (.node 66733867200 (.leaf 66678440400) .empty) (.leaf 67070123120)) (.node 67587439920 (.leaf 67573331280) (.leaf 67742634960))) (.node 68064963120 (.node 67908915360 (.leaf 67897830000) (.leaf 67957520400)) (.node 68279848560 (.leaf 68172405840) (.leaf 68387291280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 66592365840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 69022994040 (.node 68806829520 (.node 68602176720 (.node 68591643120 (.leaf 68494734000) .empty) (.leaf 68673805200)) (.node 68973109920 (.leaf 68906597760) (.leaf 68984195280))) (.node 69294585360 (.node 69114885840 (.leaf 69113524480) (.leaf 69139390320)) (.node 69440651280 (.leaf 69308694000) (.leaf 69477997680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70484414000 (.node 70070560560 (.node 70012362420 (.node 69811902160 (.leaf 69604975440) .empty) (.leaf 70037304480)) (.node 70203584880 (.leaf 70148158080) (.leaf 70458548160))) (.node 71044056720 (.node 70820669920 (.leaf 70569401760) (.leaf 71001730800)) (.node 71156925840 (.leaf 71101499040) (.leaf 71213360400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69505207200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 68441012640 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 64483539120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 72331974000 (.node 71829437680 (.node 71583712200 (.node 71439928560 (.leaf 71267779440) .empty) (.leaf 71700108480)) (.node 72165693600 (.leaf 71855303520) (.leaf 72243291120))) (.node 72948723120 (.node 72521008560 (.leaf 72398486160) (.leaf 72779419440)) (.node 73155061980 (.leaf 73019266320) (.leaf 73200327200))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 74571216720 (.node 74028034080 (.node 73562448960 (.node 73439205840 (.leaf 73396168560) .empty) (.leaf 73872839040)) (.node 74460363120 (.leaf 74144430360) (.leaf 74493619200))) (.node 75241005840 (.node 74726411760 (.leaf 74684085840) (.leaf 74959204320)) (.node 75438483120 (.leaf 75243728560) (.leaf 75524557680))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 73329656400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 76705148520 (.node 76287491280 (.node 75916240400 (.node 75715780140 (.leaf 75657582000) .empty) (.leaf 76222935360)) (.node 76433557200 (.leaf 76419448560) (.leaf 76588752240))) (.node 76821544800 (.node 76755032640 (.leaf 76743947280) (.leaf 76803637680)) (.node 77018523120 (.leaf 76911080400) (.leaf 77125965840))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 77985507600 (.node 77752715040 (.node 77448294000 (.node 77340851280 (.leaf 77287129920) .empty) (.leaf 77555736720)) (.node 77830312560 (.leaf 77819227200) (.leaf 77869111320))) (.node 78324114960 (.node 78154811280 (.leaf 78140702640) (.leaf 78286768560)) (.node 78647128560 (.leaf 78351324480) (.leaf 78658019440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 77233408560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 75579984480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 79890174000 (.node 79330531280 (.node 78994275360 (.node 78916677840 (.leaf 78883421760) .empty) (.leaf 79049702160)) (.node 79666787200 (.leaf 79415519040) (.leaf 79847848080))) (.node 80113896720 (.node 80059477680 (.leaf 80003043120) (.leaf 80080640640)) (.node 80313433200 (.leaf 80286045840) (.leaf 80429829480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 81794840400 (.node 81178091280 (.node 81011810880 (.node 80701420800 (.leaf 80675554960) .empty) (.leaf 81089408400)) (.node 81367125840 (.leaf 81244603440) (.leaf 81625536720))) (.node 82242285840 (.node 82046444480 (.leaf 82001179260) (.leaf 82175773680)) (.node 82408566240 (.leaf 82285323120) (.leaf 82718956320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 80546225760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 83572529040 (.node 83339736480 (.node 83134331280 (.node 82990547640 (.leaf 82874151360) .empty) (.leaf 83306480400)) (.node 83417334000 (.leaf 83360899440) (.leaf 83530203120))) (.node 84370674960 (.node 83805321600 (.leaf 83753589920) (.leaf 84089845840)) (.node 84503699280 (.leaf 84426101760) (.leaf 84536955360))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85590064560 (.node 85265565840 (.node 85069052640 (.node 84773248560 (.leaf 84762357680) .empty) (.leaf 85133608560)) (.node 85434869520 (.leaf 85279674480) (.leaf 85551265800))) (.node 85864640400 (.node 85667662080 (.leaf 85601149920) (.leaf 85757197680)) (.node 86079525840 (.leaf 85972083120) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 84561897420 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 82744822160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 78858479700 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71234523360 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 57266969760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 50 19 27935107200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (19 * (maximumGapScale / 10) : ℕ) 14665931280 =
      [0, 1862340480, 1862340480, 29797447680, 29797447680, 32590958400, 32590958400, 48886437600, 48886437600, 65181916800, 65181916800, 69372182880, 91720268640, 91720268640, 97307290080, 101963141280, 101963141280, 103359896640, 103359896640, 109412503200, 109412503200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 19 14665931280 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 50 19 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 50 19 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 50 19 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 50 19 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 50 19 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 50 19 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 50 19 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 50 19 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 50 19 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 50 19 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 50 19 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 50 19 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 50 19 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 50 19 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 50 19 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 50 19 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 50 19 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 50 19 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 50 19 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 50 19 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 50 19 20 phases = true := by
  decide +kernel

theorem exactSample_50_19 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((19 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 50 19 (by decide) 27935107200 14665931280 phases ?_ phasesBound witnessGap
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
