import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 498841200 (.node 349188840 (.node 77597520 (.node 51731680 (.leaf 25865840) .empty) (.leaf 161164080)) (.node 399072960 (.leaf 379819440) (.leaf 486748080))) (.node 1163962800 (.node 698377680 (.node 598609440 (.leaf 543182640) .empty) (.leaf 999638640)) (.node 1293292000 (.leaf 1267426160) (.leaf 1319157840))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2386123740 (.node 1962108720 (.node 1784742960 (.node 1590749160 (.leaf 1519998480) .empty) (.leaf 1939938000)) (.node 2161645200 (.leaf 2036934900) (.leaf 2361181680))) (.node 2793510720 (.node 2534852320 (.leaf 2508986480) (.leaf 2560718160)) (.node 2832309480 (.leaf 2811417840) (.leaf 3026303280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1486290960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3802278480 (.node 3661192080 (.node 3259095840 (.node 3229996770 (.leaf 3181498320) .empty) (.leaf 3491888400)) (.node 3724680960 (.leaf 3683599920) (.leaf 3750546800))) (.node 4123753920 (.node 4023985680 (.leaf 3924217440) (.leaf 4073869800)) (.node 4203959760 (.leaf 4136544720) (.leaf 4211429040))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5133688560 (.node 4917742830 (.node 4761666000 (.node 4423058640 (.leaf 4267863600) .empty) (.leaf 4888643760)) (.node 4992107120 (.leaf 4966241280) (.leaf 5043838800))) (.node 5354228880 (.node 5311902960 (.leaf 5210971920) (.leaf 5315430120)) (.node 5509423920 (.leaf 5461671600) (.leaf 5612887280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4223522160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3110955120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6285399120 (.node 6085862640 (.node 5886326160 (.node 5761615860 (.leaf 5686789680) .empty) (.leaf 5975009040)) (.node 6207801600 (.leaf 6110804700) (.leaf 6233667440))) (.node 6854447600 (.node 6750984240 (.node 6556990440 (.leaf 6536098800) .empty) (.leaf 6786798480)) (.node 6983776800 (.leaf 6887921040) (.leaf 7216569360))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7861225680 (.node 7648898400 (.node 7475227760 (.node 7449361920 (.leaf 7408280880) .empty) (.leaf 7549130160)) (.node 7748666640 (.leaf 7682154480) (.leaf 7798550760))) (.node 8486346960 (.node 8096007920 (.leaf 7936110000) (.leaf 8458129680)) (.node 8642423790 (.leaf 8613324720) (.leaf 8690922240))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7385873040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9544494960 (.node 9186352560 (.node 9078909840 (.node 9040111080 (.leaf 9036583920) .empty) (.leaf 9137107980)) (.node 9411470640 (.leaf 9211934160) (.leaf 9486296820))) (.node 9699690000 (.node 9586820880 (.leaf 9571882320) (.leaf 9611007120)) (.node 9958348400 (.leaf 9932482560) (.leaf 10092242160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11148177040 (.node 10824854040 (.node 10511479440 (.node 10475665200 (.leaf 10402151760) .empty) (.leaf 10708457760)) (.node 10941250320 (.leaf 10916745840) (.leaf 11074274640))) (.node 11373579360 (.node 11199908720 (.leaf 11174042880) (.leaf 11273811120)) (.node 11523231720 (.leaf 11406835440) (.leaf 11836606320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10330169850 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8716788080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5648282640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12776203440 (.node 12441469040 (.node 12389737360 (.node 12211027920 (.leaf 12182810640) .empty) (.leaf 12415603200)) (.node 12737078640 (.leaf 12648395760) (.leaf 12761264880))) (.node 13136151600 (.node 12911033520 (.node 12861788940 (.leaf 12803590800) .empty) (.leaf 12936615120)) (.node 13210977780 (.leaf 13161733200) (.leaf 13269175920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14236160400 (.node 13683029360 (.node 13631297680 (.node 13335688080 (.leaf 13311501840) .empty) (.leaf 13657163520)) (.node 13889956080 (.leaf 13861738800) (.leaf 14083949880))) (.node 14665931280 (.node 14486860080 (.leaf 14411975760) (.leaf 14549535000)) (.node 14798955600 (.leaf 14699187360) (.leaf 14872858000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13296563280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15980524560 (.node 15597101520 (.node 15460164720 (.node 15364308960 (.leaf 15131516400) .empty) (.leaf 15561287280)) (.node 15742596870 (.leaf 15670614960) (.leaf 15791095320))) (.node 16262223120 (.node 16140284160 (.leaf 16114418320) (.leaf 16185209040)) (.node 16461759600 (.leaf 16373076720) (.leaf 16485945840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17381844480 (.node 16993856880 (.node 16860832560 (.node 16735198480 (.leaf 16661296080) .empty) (.leaf 16886414160)) (.node 17036182800 (.leaf 17032655640) (.leaf 17355978640))) (.node 17614637040 (.node 17459442000 (.leaf 17430342930) (.leaf 17586419760)) (.node 17976758800 (.leaf 17925027120) (.leaf 18136656720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16586469900 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14898723840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18623404800 (.node 18423868320 (.node 18324100080 (.node 18274215960 (.leaf 18224331840) .empty) (.leaf 18390612240)) (.node 18545807280 (.leaf 18523636560) (.leaf 18597538960))) (.node 19088989920 (.node 18686893680 (.leaf 18664485840) (.leaf 18856197360)) (.node 19218319120 (.leaf 19184845680) (.leaf 19321782480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20311150860 (.node 19864965120 (.node 19787367600 (.node 19554575040 (.leaf 19536667920) .empty) (.leaf 19839099280)) (.node 19986904080 (.leaf 19961962020) (.leaf 20186440560))) (.node 20611095120 (.node 20408147760 (.leaf 20385977040) (.leaf 20563342800)) (.node 20757336600 (.leaf 20718537840) (.leaf 20861794800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19515776280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21649708080 (.node 21184122960 (.node 21106525440 (.node 21080659600 (.leaf 21028927920) .empty) (.leaf 21155023890)) (.node 21348447120 (.leaf 21311100720) (.leaf 21453672240))) (.node 21868806960 (.node 21849244560 (.leaf 21804903120) (.leaf 21861337680)) (.node 21949012800 (.leaf 21936222000) (.leaf 21998896920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22842769950 (.node 22348085760 (.node 22296354080 (.node 22270488240 (.leaf 22186921680) .empty) (.leaf 22322219920)) (.node 22580878320 (.leaf 22411574640) (.leaf 22813670880))) (.node 23240457240 (.node 22961811600 (.leaf 22891268400) (.leaf 23046463440)) (.node 23279256000 (.leaf 23261348880) (.leaf 23512048560))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22048781040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20939078160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18211541040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12017915910 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24482017560 (.node 24035831820 (.node 23711585040 (.node 23686642980 (.leaf 23563780240) .empty) (.leaf 23911121520)) (.node 24132828720 (.leaf 24094029960) (.leaf 24288023760))) (.node 24779474720 (.node 24586475760 (.node 24552768240 (.leaf 24530516010) .empty) (.leaf 24753608880)) (.node 24908803920 (.leaf 24805340560) (.leaf 25073128080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 26136255600 (.node 25673693760 (.node 25573925520 (.node 25529584080 (.leaf 25474157280) .empty) (.leaf 25586018640)) (.node 25911602640 (.leaf 25723577880) (.leaf 25995169200))) (.node 26722135440 (.node 26615949360 (.leaf 26207541360) (.leaf 26686492560)) (.node 27003936960 (.leaf 26771144400) (.leaf 27037193040))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25374389040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 27857509680 (.node 27635802480 (.node 27436266000 (.node 27411323940 (.leaf 27236729520) .empty) (.leaf 27469522080)) (.node 27757089360 (.leaf 27702314640) (.leaf 27786966480))) (.node 28561856400 (.node 28311156720 (.leaf 28255196970) (.leaf 28478289840)) (.node 28749881160 (.leaf 28633484880) (.leaf 28999301760))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 59090511480 (.node 58692824190 (.node 58430932560 (.node 58332914640 (.leaf 58261628880) .empty) (.leaf 58663725120)) (.node 58811865840 (.leaf 58741322640) (.leaf 58896517680))) (.node 59187508380 (.node 59129310240 (.leaf 59111403120) (.leaf 59162566320)) (.node 59536697220 (.leaf 59362102800) (.leaf 59561639280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 29099070000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 27062135100 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60603663120 (.node 59982882960 (.node 59882462640 (.node 59827687920 (.leaf 59761175760) .empty) (.leaf 59912339760)) (.node 60402822480 (.leaf 60380570250) (.leaf 60436530000))) (.node 61224443280 (.node 60875254440 (.node 60758858160 (.leaf 60687229680) .empty) (.leaf 61124675040)) (.node 61423979760 (.leaf 61324211520) (.leaf 61573632120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 62887247280 (.node 62536546800 (.node 62068316310 (.node 61986309840 (.leaf 61845223440) .empty) (.leaf 62466003600)) (.node 62621198640 (.leaf 62566423920) (.leaf 62853991200))) (.node 63286320240 (.node 63086783760 (.leaf 62912189340) (.leaf 63261378180)) (.node 63552368880 (.leaf 63319576320) (.leaf 63601377840))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61761656880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 64949124240 (.node 64411910640 (.node 64187257680 (.node 64134350280 (.leaf 63707563920) .empty) (.leaf 64328344080)) (.node 64749587760 (.leaf 64599935400) (.leaf 64849356000))) (.node 65770745040 (.node 65569904400 (.leaf 65414709360) (.leaf 65737037520)) (.node 65841495720 (.leaf 65792997270) (.leaf 66035489520))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 67062164400 (.node 66759733040 (.node 66611928240 (.node 66412391760 (.leaf 66291104880) .empty) (.leaf 66636870300)) (.node 66811464720 (.leaf 66785598880) (.leaf 67044257280))) (.node 67432244880 (.node 67277049840 (.leaf 67083056040) (.leaf 67361701680)) (.node 67509842400 (.leaf 67480743330) (.leaf 67742634960))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 66190684560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 63637020720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59594895360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 68374500480 (.node 68136591600 (.node 68027159200 (.node 68001293360 (.leaf 67975427520) .empty) (.leaf 68053025040)) (.node 68324616360 (.leaf 68274732240) (.leaf 68355246960))) (.node 68518610160 (.node 68462175600 (.node 68454706320 (.leaf 68387291280) .empty) (.leaf 68474268720)) (.node 68673805200 (.leaf 68574036960) (.leaf 68869841040))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 69760170480 (.node 69294585360 (.node 69242853680 (.node 69139390320 (.leaf 69012412560) .empty) (.leaf 69268719520)) (.node 69566176680 (.leaf 69461718480) (.leaf 69604975440))) (.node 70137072720 (.node 69937536240 (.leaf 69915365520) (.leaf 70012362420)) (.node 70361551260 (.leaf 70336609200) (.leaf 70458548160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 68975066160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 71234523360 (.node 71001730800 (.node 70786845360 (.node 70768938240 (.leaf 70536145680) .empty) (.leaf 70807737000)) (.node 71156925840 (.leaf 71086382640) (.leaf 71205424290))) (.node 71700108480 (.node 71636619600 (.leaf 71467315920) (.leaf 71659027440)) (.node 71777706000 (.leaf 71725974320) (.leaf 71899644960))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 72708876240 (.node 72186856560 (.node 72111972240 (.node 72099181440 (.leaf 72049297320) .empty) (.leaf 72179387280)) (.node 72346754480 (.leaf 72243291120) (.leaf 72398486160))) (.node 72941668800 (.node 72864071280 (.leaf 72737093520) (.leaf 72893170350)) (.node 73019266320 (.leaf 72967534640) (.leaf 73287330480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 71999413200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 70484414000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 73950436560 (.node 73623710160 (.node 73462680720 (.node 73437099120 (.leaf 73329656400) .empty) (.leaf 73588314800)) (.node 73737043380 (.leaf 73662217200) (.leaf 73861753680))) (.node 74144430360 (.node 74086232220 (.leaf 74061290160) (.leaf 74138304240)) (.node 74209094960 (.leaf 74183229120) (.leaf 74260826640))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 75191996880 (.node 74762226000 (.node 74580916410 (.node 74532417960 (.leaf 74511526320) .empty) (.leaf 74726411760)) (.node 74863348560 (.leaf 74829875120) (.leaf 74959204320))) (.node 75624325920 (.node 75450655280 (.leaf 75424789440) (.leaf 75524557680)) (.node 75724094160 (.leaf 75657582000) (.leaf 75773978280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 74342988720 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 77112535500 (.node 76666349760 (.node 76433557200 (.node 76087352880 (.leaf 75911537520) .empty) (.leaf 76461774480)) (.node 77012011440 (.leaf 76692215600) (.leaf 77054337360))) (.node 77461724340 (.node 77187361680 (.leaf 77161780080) (.leaf 77386898160)) (.node 77547309840 (.leaf 77519922480) (.leaf 77562248400))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 78486906960 (.node 78067669680 (.node 77907910080 (.node 77882044240 (.leaf 77675117520) .empty) (.leaf 77933775920)) (.node 78305597370 (.leaf 78112485360) (.leaf 78451092720))) (.node 78916677840 (.node 78800281560 (.leaf 78683885280) (.leaf 78892173360)) (.node 79123604560 (.leaf 79049702160) (.leaf 79149470400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 77586434640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 75836653200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 73290857640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 67911938640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23537914400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 69 23279256000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (69 * (maximumGapScale / 10) : ℕ) 60758858160 =
      [0, 465585120, 5121436320, 8380532160, 14433138720, 20951330400, 23279256000, 30728617920, 54007873920, 54007873920, 58198140000, 60991650720, 67509842400, 73562448960, 79149470400, 87530002560, 88461172800, 88926757920, 90789098400, 95444949600, 99169630560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 69 60758858160 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 69 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 69 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 69 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 69 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 69 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 69 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 69 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 69 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 69 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 69 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 69 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 69 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 69 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 69 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 69 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 69 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 69 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 69 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 69 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 69 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 69 20 phases = true := by
  decide +kernel

theorem exactSample_43_69 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((69 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 69 (by decide) 23279256000 60758858160 phases ?_ phasesBound witnessGap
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
