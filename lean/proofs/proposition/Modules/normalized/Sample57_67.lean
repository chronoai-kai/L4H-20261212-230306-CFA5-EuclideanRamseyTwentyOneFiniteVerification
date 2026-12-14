import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 465585120 (.node 287567280 (.node 260179920 (.leaf 232792560) .empty) (.leaf 314954640)) (.node 805820400 (.leaf 698377680) (.leaf 814773960))) (.node 1378848240 (.node 1163962800 (.leaf 1079310960) (.leaf 1222160940)) (.node 1629547920 (.leaf 1430011440) (.leaf 1862340480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3153281040 (.node 2560718160 (.node 2306762640 (.leaf 2028620880) (.leaf 2444321880)) (.node 2793510720 (.leaf 2627230320) (.leaf 3026303280))) (.node 3491888400 (.node 3259095840 (.leaf 3200897700) (.leaf 3336693360)) (.node 3608284680 (.leaf 3591656640) (.leaf 3647083440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1939938000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5227251120 (.node 4788875520 (.node 4733448720 (.node 4556082960 (.leaf 4423058640) .empty) (.leaf 4772247480)) (.node 5043838800 (.leaf 4888643760) (.leaf 5179634460))) (.node 5819814000 (.node 5587021440 (.leaf 5354228880) (.leaf 5753301840)) (.node 6073769520 (.leaf 5936210280) (.leaf 6351911280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7536659130 (.node 7061374320 (.node 6750984240 (.leaf 6518191680) (.leaf 6950520720)) (.node 7216569360 (.leaf 7158371220) (.leaf 7301221200))) (.node 7914947040 (.node 7574711760 (.leaf 7549130160) (.leaf 7682154480)) (.node 8065577520 (.leaf 8038190160) (.leaf 8092964880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6440594160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9344958480 (.node 9078909840 (.node 8720767440 (.node 8613324720 (.leaf 8147739600) .empty) (.leaf 8729721000)) (.node 9137107980 (.leaf 9112165920) (.leaf 9293795280))) (.node 9777287520 (.node 9515395890 (.leaf 9375191280) (.leaf 9544494960)) (.node 9866823120 (.leaf 9854885040) (.leaf 9893683800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11174042880 (.node 10708457760 (.node 10439850960 (.leaf 10309384800) (.leaf 10475665200)) (.node 11012878800 (.leaf 10941250320) (.leaf 11115844740))) (.node 11506603680 (.node 11406835440 (.leaf 11273811120) (.leaf 11494132650)) (.node 11585906640 (.leaf 11562030480) (.leaf 11872420560))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10221709680 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13152779640 (.node 12803590800 (.node 12471030000 (.leaf 12415603200) (.leaf 12687194520)) (.node 13094581500 (.leaf 13069639440) (.leaf 13142198160))) (.node 13734761040 (.node 13472869410 (.leaf 13269175920) (.leaf 13668248880)) (.node 14122748640 (.leaf 13851157320) (.leaf 14200346160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15216168240 (.node 14865467760 (.node 14433138720 (.leaf 14369649840) (.leaf 14665931280)) (.node 15073318260 (.leaf 14976321360) (.leaf 15131516400))) (.node 15870975120 (.node 15829894080 (.leaf 15451606170) (.leaf 15843587760)) (.node 15925749840 (.leaf 15898362480) (.leaf 16062686640))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14266858320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12295679760 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8120352240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17808630840 (.node 17290138320 (.node 16993856880 (.node 16683466800 (.leaf 16644668040) .empty) (.leaf 17027112960)) (.node 17769832080 (.leaf 17459442000) (.leaf 17781770160))) (.node 18136656720 (.node 17991539280 (.leaf 17925027120) (.leaf 18080222160)) (.node 18390612240 (.leaf 18354798000) (.leaf 18590148720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19787367600 (.node 19188758160 (.node 18927825840 (.leaf 18856197360) (.leaf 19088989920)) (.node 19476977520 (.leaf 19364108400) (.leaf 19500853680))) (.node 39923924040 (.node 39807527760 (.leaf 39691131480) (.leaf 39914970480)) (.node 40195515360 (.leaf 39940552080) (.leaf 40273112880))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18623404800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 41087886840 (.node 40738698000 (.node 40539161520 (.leaf 40487998320) (.leaf 40709598930)) (.node 41049088080 (.leaf 40971490560) (.leaf 41061026160))) (.node 41669868240 (.node 41503587840 (.leaf 41415912720) (.leaf 41634054000)) (.node 42135453360 (.leaf 41902660800) (.leaf 42207081840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 43066623600 (.node 42601038480 (.node 42368245920 (.leaf 42310047780) (.leaf 42468014160)) (.node 42700806720 (.leaf 42688335690) (.leaf 42756233520))) (.node 43665233040 (.node 43532208720 (.leaf 43489882800) (.leaf 43609806240)) (.node 43997793840 (.leaf 43881397560) (.leaf 44263842480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 42262431120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 40331311020 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 45563852880 (.node 44862451920 (.node 44667072450 (.node 44463378960 (.leaf 44336401200) .empty) (.leaf 44696171520)) (.node 45394549200 (.leaf 45045360360) (.leaf 45461061360))) (.node 46170524400 (.node 45860134320 (.leaf 45627341760) (.leaf 46059670800)) (.node 46325719440 (.leaf 46267521300) (.leaf 46410371280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 47838871080 (.node 47119952880 (.node 47065178160 (.leaf 47024097120) (.leaf 47092565520)) (.node 47256889680 (.leaf 47147340240) (.leaf 47567279760))) (.node 48246258060 (.node 48188059920 (.leaf 47877669840) (.leaf 48221316000)) (.node 48484341360 (.leaf 48402945360) (.leaf 48624545970))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 46645809210 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 49418534880 (.node 49119230160 (.node 48975973200 (.leaf 48964035120) (.leaf 49002833880)) (.node 49274425200 (.leaf 49185742320) (.leaf 49330859760))) (.node 50050400400 (.node 49584815280 (.leaf 49549001040) (.leaf 49817607840)) (.node 50283192960 (.leaf 50122028880) (.leaf 50382961200))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 51679948320 (.node 51268084560 (.node 50695056720 (.leaf 50671180560) (.leaf 50981570640)) (.node 51404829840 (.leaf 51291960720) (.leaf 51580180080))) (.node 52178789520 (.node 51912740880 (.leaf 51841112400) (.leaf 52145533440)) (.node 52414140240 (.leaf 52378326000) (.leaf 52777398960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 50558311440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 48653645040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 44288784540 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16528271760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 54325318320 (.node 53775081360 (.node 53478799920 (.node 53309496240 (.leaf 52960307400) .empty) (.leaf 53741825280)) (.node 54085471440 (.leaf 53974617840) (.leaf 54240666480))) (.node 54925350480 (.node 54870575760 (.leaf 54706251600) (.leaf 54897963120)) (.node 54952737840 (.leaf 54939044160) (.leaf 55171836720))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 56568592080 (.node 56103006960 (.node 55792616880 (.leaf 55637421840) (.leaf 55903470480)) (.node 56399288400 (.leaf 56335799520) (.leaf 56502079920))) (.node 57100689360 (.node 56917780920 (.leaf 56646189600) (.leaf 57034177200)) (.node 57499762320 (.leaf 57296068830) (.leaf 57626740080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 55552770000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 58896517680 (.node 58297908240 (.node 57965347440 (.leaf 57699298800) (.leaf 58081743720)) (.node 58473258480 (.leaf 58353335040) (.leaf 58610003760))) (.node 59495127120 (.node 59206907760 (.leaf 59183031600) (.leaf 59274805590)) (.node 59653093500 (.leaf 59594895360) (.leaf 59756059440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 60914053200 (.node 60459553440 (.node 60293273040 (.leaf 60060480480) (.leaf 60329087280)) (.node 60875254440 (.leaf 60547228560) (.leaf 60902115120))) (.node 61423979760 (.node 61253542350 (.leaf 61224443280) (.leaf 61393746960)) (.node 61631830260 (.leaf 61475142960) (.leaf 61656772320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 59827687920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 57674356740 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 62730748080 (.node 62310808560 (.node 62048170800 (.node 62039217240 (.leaf 62000418480) .empty) (.leaf 62155613520)) (.node 62675973360 (.leaf 62621198640) (.leaf 62703360720))) (.node 63232279110 (.node 62853991200 (.leaf 62758135440) (.leaf 63219808080)) (.node 63552368880 (.leaf 63467717040) (.leaf 63610567020))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 64949124240 (.node 64328344080 (.node 64017954000 (.leaf 63818417520) (.leaf 64250746560)) (.node 64483539120 (.leaf 64417026960) (.leaf 64832727960))) (.node 65414709360 (.node 65181916800 (.leaf 65015636400) (.leaf 65211015870)) (.node 65589303780 (.leaf 65541687120) (.leaf 65725099440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 63707563920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 66811464720 (.node 66212855280 (.node 65996690760 (.leaf 65980062720) (.leaf 66035489520)) (.node 66345879600 (.leaf 66229483320) (.leaf 66388205520))) (.node 67277049840 (.node 67160653560 (.leaf 67121854800) (.leaf 67177281600)) (.node 67568040540 (.leaf 67509842400) (.leaf 67615657200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 68829000240 (.node 68374500480 (.node 68141707920 (.leaf 67975427520) (.leaf 68208220080)) (.node 68790201480 (.leaf 68462175600) (.leaf 68817062160))) (.node 69390090000 (.node 69139390320 (.leaf 68906597760) (.leaf 69338926800)) (.node 69604975440 (.leaf 69546777300) (.leaf 69682572960))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 67742634960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 65880294480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 61690028400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 70563533040 (.node 70303353120 (.node 69963117840 (.node 69954164280 (.leaf 69937536240) .empty) (.leaf 70070560560)) (.node 70508758320 (.leaf 70481370960) (.leaf 70536145680))) (.node 71118127080 (.node 71001730800 (.leaf 70768938240) (.leaf 71109173520)) (.node 71389718400 (.leaf 71134755120) (.leaf 71525514060))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 72697790880 (.node 72243291120 (.node 71932901040 (.leaf 71733364560) (.leaf 72165693600)) (.node 72282089880 (.leaf 72255229200) (.leaf 72610115760))) (.node 73096863840 (.node 72864071280 (.leaf 72828257040) (.leaf 72930583440)) (.node 73456634160 (.leaf 73329656400) (.leaf 73504250820))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 71682201360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 74859436080 (.node 73950436560 (.node 73882538730 (.leaf 73795241520) (.leaf 73895009760)) (.node 74684085840 (.leaf 74260826640) (.leaf 74726411760))) (.node 75482987580 (.node 75191996880 (.leaf 75075600600) (.leaf 75458045520)) (.node 75657582000 (.leaf 75530604240) (.leaf 75861275490))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 77054337360 (.node 76588752240 (.node 76123167120 (.leaf 76056654960) (.leaf 76239563400)) (.node 76743947280 (.leaf 76655264400) (.leaf 76821544800))) (.node 77519922480 (.node 77364727440 (.leaf 77253873840) (.leaf 77461724340)) (.node 77840012250 (.leaf 77604574320) (.leaf 77852483280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 75890374560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 73562448960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 79033074120 (.node 78451092720 (.node 78341543280 (.node 78314155920 (.leaf 78286768560) .empty) (.leaf 78368930640)) (.node 78916677840 (.leaf 78761482800) (.leaf 79024120560))) (.node 79440461100 (.node 79382262960 (.leaf 79071872880) (.leaf 79415519040)) (.node 79597148400 (.leaf 79498659240) (.leaf 79678544400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 80612737920 (.node 80197036920 (.node 80158238160 (.leaf 79847848080) (.leaf 80170176240)) (.node 80468628240 (.leaf 80379945360) (.leaf 80525062800))) (.node 81244603440 (.node 80779018320 (.leaf 80743204080) (.leaf 81011810880)) (.node 81419197860 (.leaf 81316231920) (.leaf 81477396000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 79818749010 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 82774383120 (.node 81889259760 (.node 81797485770 (.leaf 81752514480) (.leaf 81865383600)) (.node 82462287600 (.leaf 82175773680) (.leaf 82599032880))) (.node 83106943920 (.node 82990547640 (.leaf 82874151360) (.leaf 83035315440)) (.node 83372992560 (.leaf 83339736480) (.leaf 83572529040))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85168820880 (.node 84503699280 (.node 84154510440 (.leaf 84038114160) (.leaf 84426101760)) (.node 84936028320 (.leaf 84673002960) (.leaf 84969284400))) (.node 85900454640 (.node 85434869520 (.leaf 85279674480) (.leaf 85519521360)) (.node 86119553520 (.leaf 86092166160) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83971602000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81577164240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 78218300160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 69689627280 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 52843911120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 67 31659788160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (67 * (maximumGapScale / 10) : ℕ) 15829894080 =
      [0, 0, 232792560, 6983776800, 6983776800, 38643564960, 38643564960, 39807527760, 53775081360, 53775081360, 61690028400, 61690028400, 69372182880, 77519922480, 77519922480, 79149470400, 85202076960, 85202076960, 101264763600, 101264763600, 101963141280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 67 15829894080 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 67 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 67 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 67 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 67 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 67 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 67 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 67 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 67 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 67 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 67 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 67 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 67 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 67 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 67 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 67 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 67 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 67 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 67 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 67 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 67 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 67 20 phases = true := by
  decide +kernel

theorem exactSample_57_67 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 67 (by decide) 31659788160 15829894080 phases ?_ phasesBound witnessGap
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
