import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 867681360 (.node 387987600 (.node 66512160 (.leaf 17907120) (.leaf 232792560)) (.node 543182640 (.leaf 465585120) (.leaf 698377680))) (.node 1263731040 (.node 1036985040 (.leaf 931170240) (.leaf 1081800720)) (.node 1343034000 (.leaf 1273512240) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 1862340480 (.node 1656935280 (.leaf 1629547920) (.leaf 1829084400)) (.node 2327925600 (.leaf 2095133040) (.leaf 2394437760))) (.node 2959791120 (.node 2668160880 (.leaf 2638315680) (.leaf 2793510720)) (.node 3259095840 (.leaf 3026303280) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1465223760 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4190266080 (.node 3724680960 (.node 3525144480 (.leaf 3449562480) (.leaf 3540897360)) (.node 3993287760 (.leaf 3957473520) (.leaf 4090497840))) (.node 9421972560 (.node 4578253680 (.leaf 4423058640) (.leaf 4655851200)) (.node 9744031440 (.leaf 9544494960) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 10874738160 (.node 10475665200 (.node 10242872640 (.leaf 9938451600) (.leaf 10375896960)) (.node 10856598480 (.leaf 10708457760) (.leaf 10863652800))) (.node 11263578480 (.node 11174042880 (.leaf 11025902160) (.leaf 11195205840)) (.node 11506603680 (.leaf 11406835440) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 9777287520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3280258800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 12648395760 (.node 12338005680 (.node 12005444880 (.leaf 11651880240) (.leaf 12105213120)) (.node 12588705360 (.leaf 12570798240) (.leaf 12637310400))) (.node 13036383360 (.node 12881188320 (.leaf 12803590800) (.leaf 12958785840)) (.node 13269175920 (.leaf 13113980880) (.leaf 13438479600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 14419445040 (.node 13913832240 (.node 13734761040 (.leaf 13607783280) (.leaf 13768017120)) (.node 14227733520 (.leaf 13967553600) (.leaf 14399882640))) (.node 14802868080 (.node 14611156560 (.leaf 14433138720) (.leaf 14665931280)) (.node 15053918880 (.leaf 14898723840) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 13501968480 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 16295479200 (.node 15829894080 (.node 15364308960 (.leaf 15303047760) (.leaf 15530589360)) (.node 16029430560 (.leaf 16020360720) (.leaf 16189664400))) (.node 16838661840 (.node 16661296080 (.leaf 16564086000) (.leaf 16761064320)) (.node 17071454400 (.leaf 16993856880) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17889212880 (.node 17459442000 (.node 17226649440 (.leaf 17208742320) (.leaf 17304246960)) (.node 17692234560 (.leaf 17532955440) (.leaf 17792002800))) (.node 18390612240 (.node 18157819680 (.leaf 17925027120) (.leaf 18357356160)) (.node 18533869200 (.leaf 18432938160) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 17149051920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 15238959120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 11639628000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19554575040 (.node 18922709520 (.node 18771545520 (.leaf 18623404800) (.leaf 18856197360)) (.node 19321782480 (.leaf 19088989920) (.leaf 19488062880))) (.node 20252952720 (.node 20020160160 (.leaf 19858996080) (.leaf 20053416240)) (.node 20618769600 (.leaf 20485745280) (.leaf 20800699920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21375834480 (.node 21184122960 (.node 21014819280 (.leaf 20992411440) (.leaf 21028927920)) (.node 21339318000 (.leaf 21261720480) (.leaf 21353426640))) (.node 21749476320 (.node 21494513040 (.leaf 21416915520) (.leaf 21649708080)) (.node 22115293200 (.leaf 21882500640) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20951330400 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23445536400 (.node 22880183040 (.node 22509249840 (.leaf 22348085760) (.leaf 22813670880)) (.node 23279256000 (.leaf 23046463440) (.leaf 23414030640))) (.node 23834376720 (.node 23744841120 (.leaf 23596700400) (.leaf 23766004080)) (.node 24010889760 (.leaf 23977633680) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25208108640 (.node 24908803920 (.node 24576243120 (.leaf 24443218800) (.leaf 24676011360)) (.node 25141596480 (.leaf 25063998960) (.leaf 25159503600))) (.node 25529584080 (.node 25296791520 (.leaf 25219194000) (.leaf 25374389040)) (.node 25706949840 (.leaf 25607181600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 24210426240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22314829680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26538351840 (.node 26305559280 (.node 26072766720 (.leaf 25839974160) (.leaf 26178581520)) (.node 26347885200 (.leaf 26338815360) (.leaf 26484630480))) (.node 27129286800 (.node 27003936960 (.leaf 26837656560) (.leaf 27065198160)) (.node 27469522080 (.leaf 27373666320) (.leaf 27565377840))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28600228800 (.node 27968363280 (.node 27935107200 (.leaf 27757089360) (.leaf 27948800880)) (.node 28454413680 (.leaf 28400692320) (.leaf 28591158960))) (.node 28929766320 (.node 28760462640 (.leaf 28633484880) (.leaf 28866277440)) (.node 29232094320 (.leaf 29099070000) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27702314640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29779540560 (.node 29487057600 (.node 29331862560 (.leaf 29295105840) (.leaf 29409460080)) (.node 29719850160 (.leaf 29564655120) (.leaf 29730935520))) (.node 30362801040 (.node 30030240240 (.leaf 29797447680) (.leaf 30263032800)) (.node 30861642240 (.leaf 30728617920) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31659788160 (.node 31342343760 (.node 31173040080 (.leaf 31104667440) (.leaf 31194203040)) (.node 31504593120 (.leaf 31493507760) (.leaf 31511647440))) (.node 32590958400 (.node 31992348960 (.leaf 31892580720) (.leaf 32429794320)) (.node 32823750960 (.leaf 32624214480) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30961410480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29254265040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25804159920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18602241840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33910116240 (.node 33522128640 (.node 33289336080 (.leaf 33189567840) (.leaf 33444531120)) (.node 33677323680 (.leaf 33599726160) (.leaf 33754921200))) (.node 34138344240 (.node 33946632720 (.leaf 33924224880) (.leaf 33987713760)) (.node 34330055760 (.leaf 34320274560) (.leaf 34399577520))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35384469120 (.node 34918884000 (.node 34686091440 (.leaf 34521767280) (.leaf 34885627920)) (.node 35151676560 (.leaf 35080048080) (.leaf 35176181040))) (.node 35724704400 (.node 35617261680 (.leaf 35450981280) (.leaf 35694859200)) (.node 36016334640 (.leaf 35850054240) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34453298880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37147041360 (.node 36581688000 (.node 36336802320 (.leaf 36315639360) (.leaf 36506106000)) (.node 37014017040 (.leaf 36781224480) (.leaf 37049831280))) (.node 37712394720 (.node 37479602160 (.leaf 37246809600) (.leaf 37634797200)) (.node 37945187280 (.leaf 37789992240) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 39087987120 (.node 38749379760 (.node 38374958160 (.leaf 38277748080) (.leaf 38643564960)) (.node 38843101440 (.leaf 38827348560) (.leaf 38918683440))) (.node 39574735200 (.node 39341942640 (.leaf 39109150080) (.leaf 39408454800)) (.node 39885125280 (.leaf 39700085040) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 38177979840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36082846800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 40903022160 (.node 40519599120 (.node 40273112880 (.leaf 40040320320) (.leaf 40505905440)) (.node 40711310640 (.leaf 40539161520) (.leaf 40738698000))) (.node 41094733680 (.node 41025211920 (.leaf 40971490560) (.leaf 41057256240)) (.node 41204283120 (.leaf 41171027040) (.leaf 41331260880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 42350338800 (.node 41902660800 (.node 41669868240 (.leaf 41500564560) (.leaf 41825063280)) (.node 42135453360 (.leaf 41980258320) (.leaf 42301733760))) (.node 42833831040 (.node 42601038480 (.leaf 42368245920) (.leaf 42800574960)) (.node 43299416160 (.leaf 42994995120) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 41437075680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 44230586400 (.node 43913142000 (.node 43675465680 (.leaf 43532208720) (.leaf 43765001280)) (.node 43931281680 (.leaf 43920196320) (.leaf 44082445680))) (.node 44696171520 (.node 44463378960 (.leaf 44320122000) (.leaf 44563147200)) (.node 45161756640 (.leaf 44708423760) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 46170524400 (.node 45693853920 (.node 45627341760 (.leaf 45394549200) (.leaf 45645248880)) (.node 46015329360 (.leaf 45860134320) (.leaf 46092926880))) (.node 46664326800 (.node 46495023120 (.leaf 46325719440) (.leaf 46558512000)) (.node 46824560640 (.leaf 46791304560) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 45195012720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 43432440480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39973808160 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 47489682240 (.node 47256889680 (.node 47024097120 (.leaf 46970375760) (.leaf 47092565520)) (.node 47456426160 (.leaf 47284277040) (.leaf 47475988560))) (.node 48110462400 (.node 47722474800 (.leaf 47667700080) (.leaf 47955267360)) (.node 48420852480 (.leaf 48295502640) (.leaf 48587132880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 49717839600 (.node 49152486240 (.node 48907600560 (.leaf 48886437600) (.leaf 49076904240)) (.node 49352022720 (.leaf 49246207920) (.leaf 49620629520))) (.node 50127997920 (.node 49895205360 (.leaf 49817607840) (.leaf 50050400400)) (.node 50283192960 (.leaf 50205595440) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 48653645040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 51413899680 (.node 50848546320 (.node 50589498960 (.leaf 50515985520) (.leaf 50748778080)) (.node 50981570640 (.leaf 50945756400) (.leaf 51214363200))) (.node 51658785360 (.node 51489481680 (.leaf 51447155760) (.leaf 51590412720)) (.node 51828089040 (.leaf 51679948320) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 52819406640 (.node 52300728480 (.node 52145533440 (.leaf 51979253040) (.leaf 52270883280)) (.node 52544606400 (.leaf 52378326000) (.leaf 52611118560))) (.node 53309496240 (.node 53076703680 (.leaf 52915539600) (.leaf 53109959760)) (.node 53665531920 (.leaf 53542288800) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 51912740880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 50360790480 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 54395861520 (.node 54071362800 (.node 54007873920 (.leaf 53857243440) (.leaf 54048954960)) (.node 54240666480 (.leaf 54085471440) (.leaf 54318264000))) (.node 54806019840 (.node 54551056560 (.leaf 54473459040) (.leaf 54706251600)) (.node 55171836720 (.leaf 54939044160) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 56653243920 (.node 56103006960 (.node 55565793360 (.leaf 55404629280) (.leaf 55936726560)) (.node 56470574160 (.leaf 56335799520) (.leaf 56502079920))) (.node 57034177200 (.node 56822547600 (.leaf 56801384640) (.leaf 56890920240)) (.node 57266969760 (.leaf 57133945440) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 55371373200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 58430932560 (.node 58198140000 (.node 57732554880 (.leaf 57632786640) (.leaf 57965347440)) (.node 58264652160 (.leaf 58216047120) (.leaf 58275737520))) (.node 58700481840 (.node 58586127600 (.leaf 58508530080) (.leaf 58663725120)) (.node 58763493360 (.leaf 58741322640) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59594895360 (.node 59362102800 (.node 59129310240 (.leaf 59065821360) (.leaf 59235125040)) (.node 59404428720 (.leaf 59395358880) (.leaf 59541174000))) (.node 60238498320 (.node 60060480480 (.leaf 59894200080) (.leaf 60185830320)) (.node 60526065600 (.leaf 60430209840) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 58896517680 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 57499762320 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 53675313120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 46938331440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32946273360 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 48 71 23744841120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (48 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 21184122960 =
      [0, 0, 1862340480, 1862340480, 3259095840, 3259095840, 4655851200, 11174042880, 11174042880, 34918884000, 34918884000, 39574735200, 39574735200, 47489682240, 47489682240, 60060480480, 60060480480, 74028034080, 74028034080, 97772875200, 97772875200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 48 71 21184122960 = 23744841120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 48 71 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 48 71 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 48 71 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 48 71 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 48 71 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 48 71 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 48 71 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 48 71 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 48 71 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 48 71 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 48 71 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 48 71 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 48 71 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 48 71 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 48 71 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 48 71 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 48 71 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 48 71 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 48 71 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 48 71 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 48 71 20 phases = true := by
  decide +kernel

theorem exactSample_48_71 :
    ramseyMaxGap ((48 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((23744841120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 48 71 (by decide) 23744841120 21184122960 phases ?_ phasesBound witnessGap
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
