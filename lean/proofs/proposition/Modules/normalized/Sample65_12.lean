import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1523733120 (.node 698377680 (.node 328648320 (.node 155195040 (.leaf 0) .empty) (.leaf 598609440)) (.node 872972100 (.leaf 775975200) (.leaf 1330243200))) (.node 2061876960 (.node 1862340480 (.leaf 1590749160) (.leaf 1946992320)) (.node 2589817230 (.leaf 2327925600) (.leaf 2670988320))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3642518880 (.node 3026303280 (.node 2974571600 (.node 2948705760 (.leaf 2896974080) .empty) (.leaf 3000437440)) (.node 3103900800 (.leaf 3052169120) (.leaf 3392120160))) (.node 4306662360 (.node 4123753920 (.leaf 3757937040) (.leaf 4190266080)) (.node 4655851200 (.leaf 4528873440) (.leaf 4743148410))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2871108240 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5915669760 (.node 5587021440 (.node 5179634460 (.node 5121436320 (.leaf 5047922880) .empty) (.leaf 5453997120)) (.node 5793948160 (.leaf 5742216480) (.leaf 5897411520))) (.node 6362996640 (.node 6185630880 (.leaf 6052606560) (.leaf 6285399120)) (.node 6917264640 (.leaf 6459993540) (.leaf 6956389440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8561593040 (.node 7534013760 (.node 7177770600 (.leaf 7110754560) (.leaf 7449361920)) (.node 8483995520 (.leaf 8458129680) (.leaf 8535727200))) (.node 8690922240 (.node 8613324720 (.leaf 8587458880) (.leaf 8639190560)) (.node 9229540320 (.leaf 8979141600) (.leaf 9344958480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6983776800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4952132640 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10766655900 (.node 10330169850 (.node 10115894880 (.node 10048878840 (.leaf 9893683800) .empty) (.leaf 10242872640)) (.node 10634944320 (.leaf 10539154080) (.leaf 10708457760))) (.node 11329237920 (.node 11041018560 (.leaf 10863652800) (.leaf 11174042880)) (.node 11484432960 (.leaf 11380969600) (.leaf 11639628000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12697776000 (.node 12221609400 (.node 11950018080 (.leaf 11872420560) (.leaf 12047014980)) (.node 12543410880 (.leaf 12504286080) (.leaf 12570798240))) (.node 13036383360 (.node 12919987080 (.leaf 12764792040) (.leaf 13011878880)) (.node 13834529280 (.leaf 13121035200) (.leaf 14122748640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11772652320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15480705240 (.node 14816561760 (.node 14277943680 (.node 14226212000 (.leaf 14200346160) .empty) (.leaf 14566163040)) (.node 15279657120 (.leaf 14931979920) (.leaf 15364308960))) (.node 15857281440 (.node 15702916320 (.leaf 15635900280) (.leaf 15829894080)) (.node 15917191290 (.leaf 15896406240) (.leaf 16295479200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17359673760 (.node 16916259360 (.node 16628040000 (.leaf 16450674240) (.leaf 16761064320)) (.node 17071454400 (.leaf 16967991040) (.leaf 17226649440))) (.node 17692234560 (.node 17537039520 (.leaf 17459442000) (.leaf 17634036420)) (.node 18091307520 (.leaf 18070522470) (.leaf 18130432320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16353677340 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 14174480320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9777287520 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19761501760 (.node 18623404800 (.node 18507008520 (.node 18351813480 (.leaf 18284797440) .empty) (.leaf 18598900320)) (.node 19421550720 (.leaf 18708056640) (.leaf 19709770080))) (.node 40209624000 (.node 39707759520 (.leaf 19787367600) (.leaf 40040320320)) (.node 40505905440 (.leaf 40418608230) (.leaf 40632883200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 42135453360 (.node 41519237760 (.node 41126685600 (.node 41038002720 (.leaf 40971490560) .empty) (.leaf 41403819600)) (.node 42057855840 (.leaf 41769636480) (.leaf 42109587520))) (.node 42264782560 (.node 42187185040 (.leaf 42161319200) (.leaf 42213050880)) (.node 42368245920 (.leaf 42290648400) (.leaf 42484642200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 40855094280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 43571007480 (.node 43008425460 (.node 42791505120 (.node 42571939410 (.leaf 42559957440) .empty) (.leaf 42833831040)) (.node 43214764320 (.leaf 43099879680) (.leaf 43299416160))) (.node 44563147200 (.node 44288784540 (.leaf 43831513440) (.leaf 44463378960)) (.node 44867702880 (.leaf 44833108320) (.leaf 45006561600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 46558512000 (.node 46092926880 (.node 45627341760 (.leaf 45294780960) (.leaf 45796645440)) (.node 46259207280 (.leaf 46219904640) (.leaf 46442115720))) (.node 47356657920 (.node 46713707040 (.leaf 46625024160) (.leaf 46990841040)) (.node 47748340640 (.leaf 47722474800) (.leaf 47800072320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 45161756640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 42490768320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 48595446900 (.node 48146978880 (.node 47903535680 (.node 47877669840 (.leaf 47851804000) .empty) (.leaf 47955267360)) (.node 48378526560 (.leaf 48158960850) (.leaf 48420852480))) (.node 49158028920 (.node 48801785760 (.leaf 48686901120) (.leaf 48886437600)) (.node 49875805980 (.leaf 49418534880) (.leaf 50050400400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 51679948320 (.node 50748778080 (.node 50454724320 (.leaf 50420129760) (.leaf 50593583040)) (.node 51383666880 (.leaf 51214363200) (.leaf 51460849440))) (.node 52145533440 (.node 51846228720 (.leaf 51806926080) (.leaf 52029137160)) (.node 52300728480 (.leaf 52212045600) (.leaf 52378326000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 50150168640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 53490557120 (.node 53387093760 (.node 53309496240 (.node 52831658880 (.leaf 52611118560) .empty) (.leaf 53335362080)) (.node 53438825440 (.leaf 53412959600) (.leaf 53464691280))) (.node 53965548000 (.node 53734000320 (.leaf 53542288800) (.leaf 53745982290)) (.node 54182468340 (.leaf 54007873920) (.leaf 54273922560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 56180604480 (.node 55462827420 (.node 54745050360 (.leaf 54473459040) (.leaf 55005556320)) (.node 55737190080 (.leaf 55637421840) (.leaf 55899313470))) (.node 56801384640 (.node 56335799520 (.leaf 56232336160) (.leaf 56547429120)) (.node 57047870880 (.leaf 56970688320) (.leaf 57067433280))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 54388807200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 52577862480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 47825938160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18157819680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 58418680320 (.node 57887749920 (.node 57732554880 (.node 57616158600 (.leaf 57433250160) .empty) (.leaf 57799067040)) (.node 58164883920 (.leaf 57965347440) (.leaf 58198140000))) (.node 58999981040 (.node 58922383520 (.leaf 58896517680) (.leaf 58974115200)) (.node 59051712720 (.leaf 59025846880) (.leaf 59077578560))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 60361741440 (.node 59769489780 (.node 59552569440 (.node 59333003730 (.leaf 59321021760) .empty) (.leaf 59594895360)) (.node 59975828640 (.leaf 59860944000) (.leaf 60060480480))) (.node 61049848860 (.node 60592577760 (.leaf 60487266840) (.leaf 60795614880)) (.node 61302040800 (.leaf 61224443280) (.leaf 61324211520))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59129310240 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 62853991200 (.node 62388406080 (.node 61922820960 (.node 61819357600 (.leaf 61767625920) .empty) (.leaf 62134450560)) (.node 62634892320 (.leaf 62557709760) (.leaf 62654454720))) (.node 63386088480 (.node 63203180040 (.leaf 63020271600) (.leaf 63319576320)) (.node 63552368880 (.leaf 63474771360) (.leaf 63785161440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 65181916800 (.node 64638734160 (.node 64561136640 (.leaf 64483539120) (.leaf 64612868320)) (.node 64716331680 (.leaf 64664600000) (.leaf 65139590880))) (.node 65647501920 (.node 65447965440 (.leaf 65356511220) (.leaf 65562850080)) (.node 66074288280 (.leaf 65948762880) (.leaf 66179599200))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 64250746560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 61486334910 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 67721472000 (.node 67073356350 (.node 66889062240 (.node 66811464720 (.leaf 66636870300) .empty) (.leaf 66911232960)) (.node 67406379040 (.leaf 67354647360) (.leaf 67509842400))) (.node 68221913760 (.node 67975427520 (.leaf 67875659280) (.leaf 68144731200)) (.node 68441012640 (.leaf 68241476160) (.leaf 68607293040))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 69837768000 (.node 69061792800 (.node 68906597760 (.leaf 68790201480) (.leaf 68973109920)) (.node 69262633440 (.leaf 69139390320) (.leaf 69372182880))) (.node 70225755600 (.node 70148158080 (.leaf 70070560560) (.leaf 70199889760)) (.node 70303353120 (.leaf 70251621440) (.leaf 70726612320))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 68759570880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72398486160 (.node 71535784320 (.node 71234523360 (.node 71034986880 (.leaf 70943532660) .empty) (.leaf 71389718400)) (.node 71766620640 (.leaf 71661309720) (.leaf 72223891740))) (.node 72941668800 (.node 72660377790 (.leaf 72476083680) (.leaf 72747675000)) (.node 73096863840 (.leaf 73045132160) (.leaf 73308493440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74726411760 (.node 74194314480 (.node 73731752640 (.leaf 73562448960) (.leaf 73828497600)) (.node 74377222920 (.leaf 74346592320) (.leaf 74493619200))) (.node 75424789440 (.node 74849654880 (.leaf 74813708970) (.leaf 74959204320)) (.node 75786911200 (.leaf 75735179520) (.leaf 75812777040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 73462680720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 70768938240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 66382636320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 77122805760 (.node 76622008320 (.node 76355959680 (.node 76313633760 (.leaf 75890374560) .empty) (.leaf 76530554100)) (.node 76821544800 (.leaf 76723526880) (.leaf 76976739840))) (.node 78063105120 (.node 77353642080 (.leaf 77248331160) (.leaf 77985507600)) (.node 78247399230 (.leaf 78163525440) (.leaf 78528690240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 79964244360 (.node 79149470400 (.node 78895514880 (.leaf 78683885280) (.leaf 79049702160)) (.node 79415519040 (.leaf 79318774080) (.leaf 79781335920))) (.node 80436676320 (.node 80313433200 (.leaf 80080640640) (.leaf 80400730410)) (.node 80745762240 (.leaf 80546225760) (.leaf 80837216460))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 78632153600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 81900655200 (.node 81451530160 (.node 81399798480 (.node 81373932640 (.leaf 81322200960) .empty) (.leaf 81425664320)) (.node 81529127680 (.leaf 81477396000) (.leaf 81554993520))) (.node 82310548320 (.node 82117575540 (.leaf 81942981120) (.leaf 82209029760)) (.node 82641358800 (.leaf 82563761280) (.leaf 82835352600))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 84482536320 (.node 84059277120 (.node 83750546880 (.leaf 83650126560) (.leaf 83805321600)) (.node 84219175040 (.leaf 84115711680) (.leaf 84270906720))) (.node 85002540480 (.node 84687482880 (.leaf 84636723600) (.leaf 84736491840)) (.node 85706460840 (.leaf 85551265800) (.leaf 85900454640))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 82940663520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 81011810880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 87012685760 (.node 86598832320 (.node 86332783680 (.node 86133247200 (.leaf 86023697760) .empty) (.leaf 86424237900)) (.node 86960954080 (.leaf 86909222400) (.leaf 86986819920))) (.node 87142014960 (.node 87064417440 (.leaf 87038551600) (.leaf 87116149120)) (.node 87530002560 (.leaf 87487676640) (.leaf 87704596980))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 89337568320 (.node 88422374040 (.node 88150782720 (.leaf 87879191400) (.leaf 88228380240)) (.node 88577569080 (.leaf 88527684960) (.leaf 89237148000))) (.node 89857928160 (.node 89492111280 (.leaf 89392343040) (.leaf 89646298560)) (.node 90223745040 (.leaf 90069557760) (.leaf 90274504320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 87796051200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 92011259340 (.node 91565073600 (.node 91293482280 (.node 91138287240 (.leaf 90589561920) .empty) (.leaf 91487476080)) (.node 91720268640 (.leaf 91574773290) (.leaf 91919805120))) (.node 92573841360 (.node 92496243840 (.leaf 92185853760) (.leaf 92547975520)) (.node 92625573040 (.leaf 92599707200) (.leaf 92651438880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 93815401680 (.node 93291618420 (.node 93074698080 (.leaf 92729036400) (.leaf 93117024000)) (.node 93728104470 (.leaf 93383072640) (.leaf 93737804160))) (.node 94979364480 (.node 94164590520 (.leaf 94009395480) (.leaf 94924589760)) (.node 95233320000 (.leaf 95079132720) (.leaf 95444949600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 92703170560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 90323513280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 85987751850 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75838642880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 57266969760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 12 33987713760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (12 * (maximumGapScale / 10) : ℕ) 87064417440 =
      [0, 10242872640, 10242872640, 16295479200, 16295479200, 32590958400, 32590958400, 49352022720, 49352022720, 60526065600, 60526065600, 60991650720, 60991650720, 61457235840, 66113087040, 66113087040, 100100800800, 100100800800, 117327450240, 133622929440, 133622929440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 12 87064417440 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 12 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 12 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 12 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 12 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 12 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 12 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 12 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 12 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 12 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 12 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 12 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 12 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 12 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 12 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 12 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 12 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 12 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 12 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 12 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 12 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 12 20 phases = true := by
  decide +kernel

theorem exactSample_65_12 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((12 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 12 (by decide) 33987713760 87064417440 phases ?_ phasesBound witnessGap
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
