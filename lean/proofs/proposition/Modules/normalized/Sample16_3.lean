import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 432329040 (.node 166280400 (.node 63488880 (.leaf 0) (.leaf 155195040)) (.node 275118480 (.leaf 232792560) (.leaf 387987600))) (.node 491450960 (.node 453332880 (.leaf 439719280) (.leaf 465585120)) (.node 543182640 (.leaf 517316800) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 867681360 (.node 698377680 (.node 620780160 (.leaf 598609440) (.leaf 670990320)) (.node 864658080 (.leaf 731633760) .empty)) (.node 1030938480 (.node 984891600 (.leaf 931170240) (.leaf 1016935920)) (.node 1079310960 (.leaf 1056520080) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 594914320 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1319157840 (.node 1199777040 (.node 1163962800 (.leaf 1128148560) (.leaf 1189828640)) (.node 1273512240 (.leaf 1241560320) (.leaf 1296987120))) (.node 1551950400 (.node 1460244240 (.leaf 1396755360) (.leaf 1465223760)) (.node 1629547920 (.leaf 1563035760) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1991669680 (.node 1888206320 (.node 1836474640 (.leaf 1784742960) (.leaf 1862340480)) (.node 1939938000 (.leaf 1914072160) .empty)) (.node 2095133040 (.node 2017535520 (.leaf 1995364800) (.leaf 2067745680)) (.node 2172730560 (.leaf 2128389120) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1671873840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1086365280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2483120640 (.node 2413691280 (.node 2381646960 (.leaf 2327925600) (.leaf 2405523120)) (.node 2453275440 (.leaf 2427693840) (.leaf 2476066320))) (.node 2596532400 (.node 2560718160 (.leaf 2524903920) (.leaf 2586584000)) (.node 2693742480 (.leaf 2638315680) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3026303280 (.node 2948705760 (.node 2856999600 (.leaf 2793510720) (.leaf 2861979120)) (.node 2977294320 (.leaf 2959791120) .empty)) (.node 3233230000 (.node 3126071520 (.leaf 3068629200) (.leaf 3181498320)) (.node 3284961680 (.leaf 3259095840) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2715913200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3569485920 (.node 3491888400 (.node 3449562480 (.leaf 3392120160) (.leaf 3464501040)) (.node 3558400560 (.leaf 3525144480) .empty)) (.node 3802278480 (.node 3661192080 (.leaf 3656212560) (.leaf 3724680960)) (.node 3850030800 (.leaf 3824449200) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4090497840 (.node 3993287760 (.node 3957473520 (.leaf 3921659280) (.leaf 3983339360)) (.node 4064916240 (.leaf 4035071040) .empty)) (.node 4258734480 (.node 4190266080 (.leaf 4112668560) (.leaf 4253754960)) (.node 4356546480 (.leaf 4345461120) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3879876000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3336693360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2264436720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9411470640 (.node 4578253680 (.node 4465384560 (.leaf 4423058640) (.leaf 4522826880)) (.node 4655851200 (.leaf 4629985360) (.leaf 9389299920))) (.node 9580309200 (.node 9466897440 (.leaf 9434945520) (.leaf 9544494960)) (.node 9651937680 (.leaf 9629146800) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 9976824000 (.node 9840776400 (.node 9777287520 (.leaf 9723566160) (.leaf 9795194640)) (.node 9854885040 (.leaf 9843799680) .empty)) (.node 10109848320 (.node 10037467440 (.leaf 10010080080) (.leaf 10087677600)) (.node 10165275120 (.leaf 10113543440) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9677519280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 10276128720 (.node 10242872640 (.node 10221709680 (.leaf 10217006800) (.leaf 10229178960)) (.node 10268738480 (.leaf 10255124880) .empty)) (.node 10542177360 (.node 10433339280 (.leaf 10320470160) (.leaf 10475665200)) (.node 10708457760 (.leaf 10553262720) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 11048693040 (.node 10941250320 (.node 10831700880 (.leaf 10818727920) (.leaf 10863652800)) (.node 11025902160 (.leaf 10977064560) .empty)) (.node 11174042880 (.node 11107530720 (.leaf 11074274640) (.leaf 11120321520)) (.node 11237531760 (.leaf 11191950000) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10808226000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10191140960 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11536164640 (.node 11458567120 (.node 11373579360 (.leaf 11251640400) (.leaf 11406835440)) (.node 11506603680 (.leaf 11484432960) (.leaf 11510298800))) (.node 11625934320 (.node 11613762160 (.leaf 11562030480) (.leaf 11618465040)) (.node 11672884080 (.leaf 11639628000) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12228456240 (.node 12105213120 (.node 11938932720 (.leaf 11872420560) (.leaf 11950018080)) (.node 12215483280 (.leaf 12204981360) .empty)) (.node 12422657520 (.node 12338005680 (.leaf 12260408160) (.leaf 12420167760)) (.node 12504286080 (.leaf 12445448400) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 11830094640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 12770334720 (.node 12637310400 (.node 12588705360 (.leaf 12570798240) (.leaf 12634287120)) (.node 12660333840 (.leaf 12648395760) .empty)) (.node 12881188320 (.node 12803590800 (.leaf 12779086320) (.leaf 12855322480)) (.node 12932920000 (.leaf 12907054160) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 13269175920 (.node 13036383360 (.node 13015220400 (.leaf 13010517520) (.leaf 13022689680)) (.node 13226850000 (.leaf 13069639440) .empty)) (.node 13601736720 (.node 13346773440 (.leaf 13335688080) (.leaf 13501968480)) (.node 13607783280 (.leaf 13605431840) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 12958785840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 12517076880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11240555040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4374049680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 13967553600 (.node 13819412880 (.node 13768017120 (.leaf 13734761040) (.leaf 13816923120)) (.node 13901041440 (.leaf 13842203760) (.leaf 13913832240))) (.node 14057089200 (.node 14034065760 (.leaf 13985460720) (.leaf 14045151120)) (.node 14175841680 (.leaf 14167090080) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 14411975760 (.node 14329675360 (.node 14277943680 (.leaf 14252077840) (.leaf 14303809520)) (.node 14407272880 (.leaf 14355541200) .empty)) (.node 14588333760 (.node 14433138720 (.leaf 14419445040) (.leaf 14466394800)) (.node 14623605360 (.leaf 14611156560) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 14200346160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 15053918880 (.node 14898723840 (.node 14739444720 (.leaf 14732443440) (.leaf 14821126320)) (.node 15002187200 (.leaf 14998492080) (.leaf 15004538640))) (.node 15216168240 (.node 15164772480 (.leaf 15131516400) (.leaf 15213678480)) (.node 15310587600 (.leaf 15297796800) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 15648833200 (.node 15453844560 (.node 15430821120 (.leaf 15382216080) (.leaf 15441906480)) (.node 15597101520 (.leaf 15525473040) .empty)) (.node 15808731120 (.node 15700564880 (.leaf 15674699040) (.leaf 15752296560)) (.node 15863150160 (.leaf 15829894080) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 15364308960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 14665931280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 16395247440 (.node 16129198800 (.node 16020360720 (.leaf 16007911920) (.leaf 16062686640)) (.node 16217881680 (.leaf 16136200080) (.leaf 16295479200))) (.node 16450674240 (.node 16401294000 (.leaf 16398942560) (.leaf 16428503520)) (.node 16561527840 (.leaf 16528271760) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 16802145360 (.node 16707342960 (.node 16694552160 (.leaf 16612923600) (.leaf 16699803120)) (.node 16778971440 (.leaf 16761064320) .empty)) (.node 16922228400 (.node 16838661840 (.leaf 16827576480) (.leaf 16850599920)) (.node 17045588560 (.leaf 16993856880) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 16610433840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 17381844480 (.node 17226649440 (.node 17149051920 (.leaf 17097320240) (.leaf 17205486480)) (.node 17304246960 (.leaf 17259905520) .empty)) (.node 17614637040 (.node 17459442000 (.leaf 17404667280) (.leaf 17525954160)) (.node 17743966240 (.leaf 17692234560) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 18096558480 (.node 17958283200 (.node 17847429600 (.leaf 17825258880) (.leaf 17925027120)) (.node 18091307520 (.leaf 18009678960) .empty)) (.node 18247355280 (.node 18175726800 (.leaf 18157819680) (.leaf 18198900720)) (.node 18390612240 (.leaf 18318983760) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 17798049360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 17071454400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 15985089120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 18701002320 (.node 18602241840 (.node 18494075600 (.leaf 18468209760) (.leaf 18545807280)) (.node 18656660880 (.leaf 18623404800) (.leaf 18660161520))) (.node 18922709520 (.node 18801422640 (.leaf 18778599840) (.leaf 18856197360)) (.node 19011392400 (.leaf 18993134160) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 19406434320 (.node 19244184960 (.node 19194804720 (.leaf 19140721600) (.leaf 19222014240)) (.node 19355038560 (.leaf 19321782480) .empty)) (.node 19572482160 (.node 19521318960 (.leaf 19488062880) (.leaf 19554575040)) (.node 19644110640 (.leaf 19595656080) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 19088989920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 19890830960 (.node 19813233440 (.node 19735635920 (.leaf 19715739120) (.leaf 19787367600)) (.node 19864965120 (.leaf 19839099280) .empty)) (.node 20053416240 (.node 19998997200 (.leaf 19942562640) (.leaf 20020160160)) (.node 20097757680 (.leaf 20056916880) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 20537476960 (.node 20389889520 (.node 20319464880 (.leaf 20252952720) (.leaf 20379930480)) (.node 20485745280 (.leaf 20408147760) .empty)) (.node 20640940320 (.node 20618769600 (.leaf 20591560080) (.leaf 20620519920)) (.node 20751793920 (.leaf 20718537840) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 20175355200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 19709770080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 21184122960 (.node 21040866000 (.node 20951330400 (.leaf 20918074320) (.leaf 20992411440)) (.node 21112494480 (.leaf 21106525440) (.leaf 21132391280))) (.node 21261720480 (.node 21235854640 (.leaf 21209988800) (.leaf 21255751440)) (.node 21339318000 (.leaf 21287586320) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 21749476320 (.node 21572110560 (.node 21450171600 (.leaf 21416915520) (.leaf 21494513040)) (.node 21716220240 (.leaf 21649708080) .empty)) (.node 21882500640 (.node 21786644880 (.leaf 21776685840) (.leaf 21804903120)) (.node 22015524960 (.leaf 21988315440) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 21395752560 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 22437621360 (.node 22270488240 (.node 22148549280 (.leaf 22115293200) (.leaf 22192890720)) (.node 22348085760 (.leaf 22314829680) .empty)) (.node 22580878320 (.node 22509249840 (.leaf 22503280800) (.leaf 22529146640)) (.node 22632610000 (.leaf 22606744160) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 22891268400 (.node 22792507920 (.node 22684341680 (.leaf 22658475840) (.leaf 22736073360)) (.node 22846926960 (.leaf 22813670880) .empty)) (.node 23173441200 (.node 23046463440 (.leaf 22968865920) (.leaf 23146231680)) (.node 23279256000 (.leaf 23183400240) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 22652506800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 22017275280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 20796135360 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 18442343920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 13657163520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 16 3 7914947040) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (16 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 21184122960 =
      [0, 3724680960, 3724680960, 4655851200, 4655851200, 9311702400, 9311702400, 13501968480, 13501968480, 15364308960, 15829894080, 15829894080, 16295479200, 16295479200, 17692234560, 17692234560, 25607181600, 25607181600, 29331862560, 33987713760, 33987713760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 16 3 21184122960 = 7914947040 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 16 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 16 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 16 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 16 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 16 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 16 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 16 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 16 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 16 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 16 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 16 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 16 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 16 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 16 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 16 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 16 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 16 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 16 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 16 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 16 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 16 3 20 phases = true := by
  decide +kernel

theorem exactSample_16_3 :
    ramseyMaxGap ((16 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((7914947040 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 16 3 (by decide) 7914947040 21184122960 phases ?_ phasesBound witnessGap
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
