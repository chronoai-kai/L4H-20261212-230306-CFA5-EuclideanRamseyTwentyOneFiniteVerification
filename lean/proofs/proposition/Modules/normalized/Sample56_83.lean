import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 972251280 (.node 670990320 (.node 369729360 (.leaf 275118480) (.leaf 465585120)) (.node 783029520 (.leaf 698377680) (.leaf 931170240))) (.node 1273512240 (.node 1086365280 (.leaf 984891600) (.leaf 1163962800)) (.node 1784742960 (.leaf 1629547920) (.leaf 1862340480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 2560718160 (.node 2327925600 (.leaf 2224462240) (.leaf 2453275440)) (.node 2793510720 (.leaf 2715913200) (.leaf 2856999600))) (.node 3647083440 (.node 3393870480 (.leaf 3364910640) (.leaf 3414290880)) (.node 3921659280 (.leaf 3724680960) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2172730560 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 9492763280 (.node 4655851200 (.node 4578253680 (.leaf 4190266080) (.leaf 4629985360)) (.node 9441031600 (.leaf 9389299920) (.leaf 9466897440))) (.node 10255124880 (.node 9777287520 (.leaf 9544494960) (.leaf 9795194640)) (.node 10708457760 (.leaf 10475665200) (.leaf 10941250320))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 12338005680 (.node 11794823040 (.node 11406835440 (.leaf 11174042880) (.leaf 11618465040)) (.node 11950018080 (.leaf 11898286400) (.leaf 12126376080))) (.node 12779086320 (.node 12570798240 (.leaf 12481262640) (.leaf 12634287120)) (.node 13036383360 (.leaf 12803590800) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 11012878800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3957473520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 14329675360 (.node 14200346160 (.node 13949646480 (.leaf 13734761040) (.leaf 13967553600)) (.node 14277943680 (.leaf 14252077840) (.leaf 14303809520))) (.node 14708257200 (.node 14407272880 (.leaf 14355541200) (.leaf 14433138720)) (.node 15216168240 (.leaf 14898723840) (.leaf 15286711440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 16295479200 (.node 15706650960 (.node 15519504000 (.leaf 15418030320) (.leaf 15597101520)) (.node 16007911920 (.leaf 15829894080) (.leaf 16217881680))) (.node 16709332640 (.node 16605869280 (.leaf 16309172880) (.leaf 16610433840)) (.node 16886414160 (.leaf 16761064320) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 15364308960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 18354798000 (.node 17798049360 (.node 17226649440 (.leaf 17116379280) (.leaf 17692234560)) (.node 18157819680 (.leaf 18002624640) (.leaf 18305960400))) (.node 19011392400 (.node 18623404800 (.leaf 18390612240) (.leaf 18856197360)) (.node 19088989920 (.leaf 19063124080) (.leaf 19114855760))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 19823181840 (.node 19554575040 (.node 19218319120 (.leaf 19166587440) (.leaf 19244184960)) (.node 19640340720 (.leaf 19572482160) (.leaf 19787367600))) (.node 20379930480 (.node 20097757680 (.leaf 20020160160) (.leaf 20330550240)) (.node 20887841520 (.leaf 20485745280) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 19140721600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 16993856880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 13269175920 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 22115293200 (.node 21395752560 (.node 21040866000 (.leaf 21028927920) (.leaf 21184122960)) (.node 21572110560 (.leaf 21416915520) (.leaf 21882500640))) (.node 23046463440 (.node 22580878320 (.leaf 22509249840) (.leaf 22813670880)) (.node 23375111760 (.leaf 23279256000) (.leaf 23469722640))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 24055231200 (.node 23925902000 (.node 23874170320 (.leaf 23822438640) (.leaf 23900036160)) (.node 23977633680 (.leaf 23951767840) (.leaf 24029365360))) (.node 24676011360 (.node 24278894640 (.leaf 24210426240) (.leaf 24485544720)) (.node 25141596480 (.leaf 24908803920) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 23676372720 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 26771144400 (.node 26383156800 (.node 25839974160 (.leaf 25446017520) (.leaf 26072766720)) (.node 26538351840 (.leaf 26501595120) (.leaf 26559514800))) (.node 27469522080 (.node 27003936960 (.leaf 26914401360) (.leaf 27067425840)) (.node 27702314640 (.leaf 27624717120) (.leaf 27857509680))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 28840411600 (.node 28711082400 (.node 28400692320 (.leaf 28382785200) (.leaf 28633484880)) (.node 28788679920 (.leaf 28736948240) (.leaf 28814545760))) (.node 29099070000 (.node 28892143280 (.leaf 28866277440) (.leaf 28943874960)) (.node 29564655120 (.leaf 29331862560) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 28167899760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 25374389040 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 30728617920 (.node 29851169040 (.node 29719850160 (.leaf 29649306960) (.leaf 29797447680)) (.node 30157218000 (.leaf 29952642720) (.leaf 30263032800))) (.node 31068853200 (.node 30961410480 (.leaf 30838888080) (.leaf 31043572560)) (.node 31344833520 (.leaf 31194203040) (.leaf 31646094480))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 32590958400 (.node 32231188080 (.node 31947355440 (.leaf 31737385680) (.leaf 32125373280)) (.node 32435763360 (.leaf 32358165840) (.leaf 32537237040))) (.node 33056543520 (.node 32739099120 (.leaf 32668555920) (.leaf 32823750960)) (.node 33289336080 (.leaf 33247010160) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 31659788160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 33754921200 (.node 33625592000 (.node 33547994480 (.leaf 33522128640) (.leaf 33599726160)) (.node 33677323680 (.leaf 33651457840) (.leaf 33703189520))) (.node 34686091440 (.node 34005620880 (.leaf 33987713760) (.leaf 34220506320)) (.node 34918884000 (.leaf 34763688960) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 36160444320 (.node 35617261680 (.node 35384469120 (.leaf 35320980240) (.leaf 35474004720)) (.node 36005249280 (.leaf 35828891280) (.leaf 36056980960))) (.node 36942388560 (.node 36548431920 (.leaf 36336802320) (.leaf 36781224480)) (.node 37246809600 (.leaf 37014017040) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 35151676560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 33362849520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 29600469360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 20951330400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 38488369920 (.node 38359040720 (.node 37712394720 (.leaf 37700142480) (.leaf 38333174880)) (.node 38436638240 (.leaf 38410772400) (.leaf 38462504080))) (.node 38918683440 (.node 38565967440 (.leaf 38514235760) (.leaf 38712033360)) (.node 39109150080 (.leaf 39013294320) (.leaf 39314555280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40273112880 (.node 39729930240 (.node 39615816240 (.leaf 39574735200) (.leaf 39628456560)) (.node 39879156240 (.leaf 39807527760) (.leaf 40224103920))) (.node 40868027200 (.node 40505905440 (.leaf 40428307920) (.leaf 40816295520)) (.node 41096840400 (.leaf 40971490560) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 39341942640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 42368245920 (.node 41902660800 (.node 41437075680 (.leaf 41359478160) (.leaf 41500564560)) (.node 42057855840 (.leaf 42008475600) (.leaf 42290648400))) (.node 43221818640 (.node 42601038480 (.leaf 42565224240) (.leaf 42833831040)) (.node 43299416160 (.leaf 43273550320) (.leaf 43325282000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 44590356720 (.node 44082445680 (.node 43997793840 (.leaf 43765001280) (.leaf 44033608080)) (.node 44540976480 (.leaf 44230586400) (.leaf 44561396880))) (.node 45239354160 (.node 45098267760 (.leaf 44696171520) (.leaf 45161756640)) (.node 45501991920 (.leaf 45394549200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 43377013680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41204283120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46868902080 (.node 46170524400 (.node 45782536800 (.leaf 45679073440) (.leaf 46092926880)) (.node 46681755120 (.leaf 46380494160) (.leaf 46791304560))) (.node 47085358320 (.node 46983016080 (.leaf 46970375760) (.leaf 47024097120)) (.node 47172237840 (.leaf 47101694640) (.leaf 47256889680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48188059920 (.node 48032864880 (.node 47680148880 (.leaf 47489682240) (.leaf 47955267360)) (.node 48110462400 (.leaf 48084596560) (.leaf 48136328240))) (.node 49352022720 (.node 48438759600 (.leaf 48420852480) (.leaf 49119230160)) (.node 49656443760 (.leaf 49584815280) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47284277040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50769941040 (.node 50283192960 (.node 50050400400 (.leaf 49907143440) (.leaf 50262030000)) (.node 50541851360 (.leaf 50438388000) (.leaf 50593583040))) (.node 51422651280 (.node 51124827600 (.leaf 50981570640) (.leaf 51214363200)) (.node 51679948320 (.leaf 51447155760) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 53076703680 (.node 52895642800 (.node 52611118560 (.leaf 52593211440) (.leaf 52843911120)) (.node 52947374480 (.leaf 52921508640) (.leaf 52999106160))) (.node 53859733200 (.node 53542288800 (.leaf 53351822160) (.leaf 53775081360)) (.node 53946612720 (.leaf 53930276400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51912740880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49817607840 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45627341760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54861446640 (.node 54240666480 (.node 54061595280 (.leaf 54048954960) (.leaf 54163068960)) (.node 54473459040 (.leaf 54350215920) (.leaf 54651476880))) (.node 55352897600 (.node 54952737840 (.leaf 54939044160) (.leaf 55249434240)) (.node 55529979120 (.leaf 55404629280) (.leaf 55637421840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56998362960 (.node 56441614320 (.node 55933703280 (.leaf 55870214400) (.leaf 56335799520)) (.node 56801384640 (.leaf 56490994560) (.leaf 56949525360))) (.node 57654957360 (.node 57266969760 (.leaf 57034177200) (.leaf 57499762320)) (.node 57732554880 (.leaf 57706689040) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55792616880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58466746800 (.node 57887749920 (.node 57810152400 (.leaf 57784286560) (.leaf 57861884080)) (.node 58283905680 (.leaf 58198140000) (.leaf 58430932560))) (.node 59023495440 (.node 58741322640 (.leaf 58663725120) (.leaf 58974115200)) (.node 59531406480 (.leaf 59129310240) (.leaf 59594895360))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60526065600 (.node 60039317520 (.node 59827687920 (.leaf 59684430960) (.leaf 59935130640)) (.node 60163943840 (.leaf 60060480480) (.leaf 60215675520))) (.node 61224443280 (.node 60807867120 (.leaf 60758858160) (.leaf 61152814800)) (.node 61690028400 (.leaf 61457235840) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59672492880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57758420720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 62569466960 (.node 62319937680 (.node 62018676720 (.leaf 61922820960) (.leaf 62113287600)) (.node 62517735280 (.leaf 62466003600) (.leaf 62543601120))) (.node 62698796160 (.node 62621198640 (.leaf 62595332800) (.leaf 62672930320)) (.node 63552368880 (.leaf 63319576320) (.leaf 63785161440))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 65557966320 (.node 65026721760 (.node 64483539120 (.leaf 64089582480) (.leaf 64716331680)) (.node 65203079760 (.leaf 65145160080) (.leaf 65414709360))) (.node 66113087040 (.node 65710990800 (.leaf 65647501920) (.leaf 65880294480)) (.node 66345879600 (.leaf 66268282080) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 64017954000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 67406379040 (.node 67277049840 (.node 67026350160 (.leaf 66811464720) (.leaf 67044257280)) (.node 67354647360 (.leaf 67328781520) (.leaf 67380513200))) (.node 67669121520 (.node 67483976560 (.leaf 67432244880) (.leaf 67509842400)) (.node 67784960880 (.leaf 67742634960) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 68906597760 (.node 68441012640 (.node 68292871920 (.leaf 68208220080) (.leaf 68363415120)) (.node 68596207680 (.leaf 68494734000) (.leaf 68800782960))) (.node 69687137520 (.node 69385876560 (.leaf 69372182880) (.leaf 69604975440)) (.node 69837768000 (.leaf 69712418160) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 67975427520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 66501074640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 61717415760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 54007873920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 37479602160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 56 83 29331862560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (83 * (maximumGapScale / 10) : ℕ) 23977633680 =
      [0, 0, 4655851200, 5121436320, 5121436320, 5587021440, 5587021440, 14898723840, 14898723840, 44230586400, 44230586400, 48886437600, 48886437600, 58663725120, 58663725120, 73096863840, 73096863840, 87064417440, 87064417440, 116396280000, 116396280000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 83 23977633680 = 29331862560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 56 83 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 56 83 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 56 83 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 56 83 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 56 83 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 56 83 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 56 83 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 56 83 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 56 83 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 56 83 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 56 83 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 56 83 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 56 83 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 56 83 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 56 83 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 56 83 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 56 83 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 56 83 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 56 83 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 56 83 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 56 83 20 phases = true := by
  decide +kernel

theorem exactSample_56_83 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((83 : ℕ) : ℝ)/10) =
      ((29331862560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 56 83 (by decide) 29331862560 23977633680 phases ?_ phasesBound witnessGap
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
