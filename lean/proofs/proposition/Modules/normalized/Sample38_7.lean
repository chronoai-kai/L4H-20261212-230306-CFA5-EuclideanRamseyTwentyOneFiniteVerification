import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 432329040 (.node 155195040 (.node 89535600 (.leaf 33256080) .empty) (.leaf 260179920)) (.node 543182640 (.leaf 465585120) (.leaf 581981400))) (.node 1206288720 (.node 1008767760 (.leaf 994659120) (.leaf 1163962800)) (.node 1396755360 (.leaf 1230474960) (.leaf 1571349780))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2061876960 (.node 1836474640 (.node 1784742960 (.node 1733011280 (.leaf 1707145440) .empty) (.leaf 1810608800)) (.node 1888206320 (.leaf 1862340480) (.leaf 1939938000))) (.node 2560718160 (.node 2261413440 (.leaf 2204682480) (.leaf 2460949920)) (.node 2775603600 (.leaf 2730021840) (.leaf 2793510720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3519275760 (.node 3292351920 (.node 3062117520 (.node 3026303280 (.leaf 2941651440) .empty) (.leaf 3142699560)) (.node 3414290880 (.leaf 3348631440) (.leaf 3466022560))) (.node 3724680960 (.node 3635145360 (.leaf 3569485920) (.leaf 3691424880)) (.node 3841077240 (.leaf 3802278480) (.leaf 4090497840))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5043838800 (.node 4423058640 (.node 4253754960 (.leaf 4190266080) (.leaf 4267863600)) (.node 4966241280 (.leaf 4465384560) (.leaf 4992107120))) (.node 5147302160 (.node 5095570480 (.leaf 5069704640) (.leaf 5121436320)) (.node 5320972800 (.leaf 5199033840) (.leaf 5463778320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4149185040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2851708860 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6321213360 (.node 6052606560 (.node 5989117680 (.node 5975009040 (.leaf 5819814000) .empty) (.leaf 6034699440)) (.node 6200747280 (.leaf 6110804700) (.leaf 6285399120))) (.node 6607727280 (.node 6440594160 (.leaf 6401795400) (.leaf 6551447760)) (.node 6725118400 (.leaf 6673386720) (.leaf 6828581760))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7449361920 (.node 7100173080 (.node 6983776800 (.leaf 6950520720) (.leaf 7061374320)) (.node 7349593680 (.leaf 7216569360) (.leaf 7408280880))) (.node 7724480400 (.node 7526959440 (.leaf 7512850800) (.leaf 7682154480)) (.node 8302934640 (.leaf 8180995680) (.leaf 8354666320))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6894241200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9248213520 (.node 8779605120 (.node 8580068640 (.node 8458129680 (.leaf 8406398000) .empty) (.leaf 8722874160)) (.node 9078909840 (.leaf 9036583920) (.leaf 9234104880))) (.node 9411470640 (.node 9352783440 (.leaf 9311702400) (.leaf 9369900540)) (.node 9580309200 (.leaf 9544494960) (.leaf 9660891240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10242872640 (.node 9984214240 (.node 9866823120 (.leaf 9810543600) (.leaf 9932482560)) (.node 10153337040 (.leaf 10087677600) (.leaf 10209616560))) (.node 10608689520 (.node 10359268920 (.leaf 10320470160) (.leaf 10439850960)) (.node 10667376720 (.leaf 10650259620) (.leaf 10708457760))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9699690000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8380532160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5520509280 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 23512048560 (.node 11562030480 (.node 10983576240 (.node 10941250320 (.leaf 10786055280) .empty) (.leaf 11440091520)) (.node 11639628000 (.leaf 11613762160) (.leaf 23476234320))) (.node 23762748240 (.node 23686642980 (.leaf 23596700400) (.leaf 23744841120)) (.node 23977633680 (.leaf 23808330000) (.leaf 24049262160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 24727743040 (.node 24598413840 (.node 24333669360 (.node 24276938400 (.leaf 24132828720) .empty) (.leaf 24476474880)) (.node 24676011360 (.leaf 24650145520) (.leaf 24701877200))) (.node 24908803920 (.node 24805340560 (.leaf 24753608880) (.leaf 24831206400)) (.node 24967002060 (.leaf 24963578640) (.leaf 25120433520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 24077401920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 26106022800 (.node 25529584080 (.node 25332063120 (.node 25307876880 (.leaf 25257992760) .empty) (.leaf 25374389040)) (.node 25956370440 (.leaf 25706949840) (.leaf 26072766720))) (.node 26448816240 (.node 26305559280 (.leaf 26278171920) (.leaf 26383156800)) (.node 26538351840 (.leaf 26505095760) (.leaf 26735330160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27336497760 (.node 27067425840 (.node 27003936960 (.leaf 26855796240) (.leaf 27021844080)) (.node 27236729520 (.leaf 27136961280) (.leaf 27308358000))) (.node 27935107200 (.node 27536034240 (.leaf 27391924560) (.leaf 27735570720)) (.node 28012704720 (.leaf 27960973040) (.leaf 28038570560))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26771144400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 25141596480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28566972720 (.node 28226097900 (.node 28167899760 (.node 28116168080 (.leaf 28090302240) .empty) (.leaf 28222674480)) (.node 28400692320 (.leaf 28379529360) (.leaf 28517088600))) (.node 28966045680 (.node 28633484880 (.leaf 28591158960) (.leaf 28788679920)) (.node 29331862560 (.leaf 29215466280) (.leaf 29365118640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30263032800 (.node 29994426000 (.node 29642252640 (.leaf 29564655120) (.leaf 29797447680)) (.node 30114892080 (.leaf 30030240240) (.leaf 30167177040))) (.node 30495825360 (.node 30326521680 (.leaf 30280939920) (.leaf 30396057120)) (.node 30595593600 (.leaf 30567453840) (.leaf 30651020400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29537267760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31349398080 (.node 31220068880 (.node 30961410480 (.node 30853967760 (.leaf 30795130080) .empty) (.leaf 31194203040)) (.node 31297666400 (.leaf 31271800560) (.leaf 31323532240))) (.node 31485193740 (.node 31426995600 (.leaf 31375263920) (.leaf 31481770320)) (.node 31659788160 (.leaf 31638625200) (.leaf 31776184440))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32765552820 (.node 32225141520 (.node 31892580720 (.leaf 31850254800) (.leaf 32047775760)) (.node 32590958400 (.leaf 32474562120) (.leaf 32624214480))) (.node 33162358320 (.node 32953080160 (.leaf 32901348480) (.leaf 33056543520)) (.node 33289336080 (.leaf 33253521840) (.leaf 33373987920))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31826068560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30728617920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 28064436400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10771946640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33987713760 (.node 33754921200 (.node 33540035760 (.node 33522128640 (.leaf 33455616480) .empty) (.leaf 33655152960)) (.node 33854689440 (.leaf 33826549680) (.leaf 33910116240))) (.node 34453298880 (.node 34113063600 (.leaf 34054225920) (.leaf 34220506320)) (.node 34530896400 (.leaf 34479164720) (.leaf 34556762240))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35085164400 (.node 34744289580 (.node 34686091440 (.node 34634359760 (.leaf 34608493920) .empty) (.leaf 34740866160)) (.node 34918884000 (.leaf 34897721040) (.leaf 35035280280))) (.node 35462066640 (.node 35151676560 (.leaf 35109350640) (.leaf 35370775440)) (.node 35617261680 (.leaf 35484237360) (.leaf 35733657960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34582628080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 36633083760 (.node 36212176000 (.node 36024648660 (.node 35927651760 (.leaf 35883310320) .empty) (.leaf 36160444320)) (.node 36421454160 (.leaf 36315639360) (.leaf 36548431920))) (.node 36799131600 (.node 36714712320 (.leaf 36685368720) (.leaf 36781224480)) (.node 37014017040 (.leaf 36914248800) (.leaf 37085645520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 37867589760 (.node 37658673360 (.node 37246809600 (.leaf 37169212080) (.leaf 37372159440)) (.node 37789992240 (.leaf 37712394720) (.leaf 37841723920))) (.node 38177979840 (.node 37945187280 (.leaf 37893455600) (.leaf 38156816880)) (.node 38344260240 (.leaf 38294376120) (.leaf 38368446480))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37113785280 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 35850054240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39283744500 (.node 38992753800 (.node 38743333200 (.node 38721162480 (.leaf 38629871280) .empty) (.leaf 38876357520)) (.node 39142406160 (.leaf 39109150080) (.leaf 39186747600))) (.node 39680550000 (.node 39471271840 (.leaf 39419540160) (.leaf 39574735200)) (.node 39807527760 (.leaf 39774271680) (.leaf 39892179600))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40505905440 (.node 40273112880 (.node 40058227440 (.leaf 39973808160) (.leaf 40173344640)) (.node 40372881120 (.leaf 40344741360) (.leaf 40428307920))) (.node 40971490560 (.node 40631255280 (.leaf 40574373840) (.leaf 40917769200)) (.node 41100819760 (.leaf 41049088080) (.leaf 41126685600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 39944464560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 41980258320 (.node 41603356080 (.node 41437075680 (.node 41415912720 (.leaf 41204283120) .empty) (.leaf 41553471960)) (.node 41825063280 (.leaf 41669868240) (.leaf 41888967120))) (.node 42445843440 (.node 42251849640 (.leaf 42002429040) (.leaf 42368245920)) (.node 42601038480 (.leaf 42542840340) (.leaf 42678636000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43532208720 (.node 43066623600 (.node 42939645840 (.leaf 42833831040) (.leaf 43033367520)) (.node 43232904000 (.leaf 43151275440) (.leaf 43432440480))) (.node 43833469680 (.node 43765001280 (.leaf 43603837200) (.leaf 43823199420)) (.node 44176865040 (.leaf 43890351120) (.leaf 44308183920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42782099360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41152551440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 38410772400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 45084159120 (.node 44696171520 (.node 44463378960 (.node 44411647280 (.leaf 44385781440) .empty) (.leaf 44675008560)) (.node 44862451920 (.leaf 44812567800) (.leaf 44928964080))) (.node 45627341760 (.node 45239354160 (.leaf 45148062960) (.leaf 45261524880)) (.node 45777972240 (.leaf 45704939280) (.leaf 45801936180))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 46791304560 (.node 46325719440 (.node 46198741680 (.node 46092926880 (.leaf 46041195200) .empty) (.leaf 46292463360)) (.node 46491999840 (.leaf 46410371280) (.leaf 46691536320))) (.node 47092565520 (.node 47024097120 (.leaf 46862933040) (.leaf 47082295260)) (.node 47323401840 (.leaf 47149446960) (.leaf 47373285960))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45937731840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 47934104400 (.node 47696608960 (.node 47644877280 (.node 47619011440 (.leaf 47567279760) .empty) (.leaf 47670743120)) (.node 47774206480 (.leaf 47722474800) (.leaf 47800072320))) (.node 48188059920 (.node 48071663640 (.leaf 47955267360) (.leaf 48121547760)) (.node 48420852480 (.leaf 48343254960) (.leaf 48498450000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 49457837520 (.node 49196827680 (.node 49037068080 (.leaf 48964035120) (.leaf 49119230160)) (.node 49300291040 (.leaf 49246207920) (.leaf 49352022720))) (.node 50050400400 (.node 49584815280 (.leaf 49551559200) (.leaf 49751095680)) (.node 50283192960 (.leaf 50205595440) (.leaf 50341391100))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 48520620720 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 47435960880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 50955704800 (.node 50826375600 (.node 50632381800 (.node 50582497680 (.leaf 50408542800) .empty) (.leaf 50695056720)) (.node 50903973120 (.leaf 50878107280) (.leaf 50929838960))) (.node 51193200240 (.node 51033302320 (.leaf 50981570640) (.leaf 51059168160)) (.node 51268084560 (.leaf 51214363200) (.leaf 51330759480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 52296163920 (.node 51757545840 (.node 51602350800 (.leaf 51447155760) (.leaf 51679948320)) (.node 51912740880 (.leaf 51779716560) (.leaf 52223130960))) (.node 52611118560 (.node 52411582080 (.leaf 52378326000) (.leaf 52505303760)) (.node 52810655040 (.leaf 52716933360) (.leaf 52843911120))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 51380643600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 53954152560 (.node 53619886320 (.node 53542288800 (.node 53464691280 (.leaf 53309496240) .empty) (.leaf 53600486940)) (.node 53841593520 (.leaf 53667638640) (.leaf 53891477640))) (.node 54188934800 (.node 54137203120 (.leaf 54085471440) (.leaf 54163068960)) (.node 54240666480 (.leaf 54214800640) (.leaf 54292398160))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 54939044160 (.node 54589855320 (.node 54473459040 (.leaf 54452296080) (.leaf 54527180400)) (.node 54861446640 (.leaf 54639739440) (.leaf 54880846020))) (.node 55637421840 (.node 55171836720 (.leaf 55016641680) (.leaf 55555259760)) (.node 55764399600 (.leaf 55670677920) (.leaf 55870214400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 54318264000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 53010191520 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 50351661360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 44359915600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33426272880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 38 7 20020160160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 50981570640 =
      [0, 5587021440, 5587021440, 9311702400, 9311702400, 18623404800, 18623404800, 28400692320, 28400692320, 34918884000, 34918884000, 35384469120, 35384469120, 35850054240, 38177979840, 38177979840, 58198140000, 58198140000, 68441012640, 77752715040, 77752715040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 7 50981570640 = 20020160160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 38 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 38 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 38 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 38 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 38 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 38 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 38 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 38 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 38 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 38 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 38 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 38 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 38 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 38 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 38 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 38 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 38 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 38 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 38 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 38 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 38 7 20 phases = true := by
  decide +kernel

theorem exactSample_38_7 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((20020160160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 38 7 (by decide) 20020160160 50981570640 phases ?_ phasesBound witnessGap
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
