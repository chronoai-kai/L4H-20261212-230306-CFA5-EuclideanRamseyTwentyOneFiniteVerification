import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1008767760 (.node 698377680 (.node 407386980 (.node 232792560 (.leaf 95855760) .empty) (.leaf 543182640)) (.node 957036080 (.leaf 725765040) (.leaf 969969000))) (.node 1355674320 (.node 1163962800 (.leaf 1128148560) (.leaf 1251260010)) (.node 1396755360 (.leaf 1375592400) (.leaf 1454953500))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2476066320 (.node 2250328080 (.node 2017535520 (.leaf 1925829360) (.leaf 2095133040)) (.node 2298826530 (.leaf 2274204240) (.leaf 2327925600))) (.node 3078034960 (.node 3026303280 (.leaf 2502520020) (.leaf 3065102040)) (.node 3142699560 (.leaf 3129766640) (.leaf 3197834640))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1629547920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4190266080 (.node 3724680960 (.node 3420259920 (.leaf 3346393050) (.leaf 3491888400)) (.node 4112668560 (.leaf 3957473520) (.leaf 4138534400))) (.node 4566315600 (.node 4423058640 (.leaf 4393959570) (.leaf 4465384560)) (.node 4888643760 (.leaf 4772247480) (.leaf 5015621520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5746300560 (.node 5354228880 (.node 5199033840 (.leaf 5160235080) (.leaf 5237832600)) (.node 5565858480 (.leaf 5441526090) (.leaf 5712371280))) (.node 6207801600 (.node 6116095440 (.leaf 5819814000) (.leaf 6175849680)) (.node 6285399120 (.leaf 6259533280) (.leaf 6440594160))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5147302160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3259095840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7449361920 (.node 7320032720 (.node 6906179280 (.node 6805758960 (.leaf 6750984240) .empty) (.leaf 7268301040)) (.node 7371764400 (.leaf 7332965640) (.leaf 7435668240))) (.node 8065577520 (.node 7682154480 (.leaf 7610526000) (.leaf 7914947040)) (.node 8147739600 (.leaf 8105413680) (.leaf 8302934640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9389299920 (.node 8756581680 (.node 8613324720 (.leaf 8380532160) (.leaf 8655650640)) (.node 9201432240 (.leaf 9078909840) (.leaf 9205887600))) (.node 9854885040 (.node 9441031600 (.leaf 9428098680) (.leaf 9544494960)) (.node 10010080080 (.leaf 9902637360) (.leaf 10475665200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8354666320 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 21882500640 (.node 21416915520 (.node 21184122960 (.leaf 21028927920) (.leaf 21208627440)) (.node 21591509940 (.leaf 21485383920) (.leaf 21649708080))) (.node 22348085760 (.node 22076494440 (.leaf 22063561520) (.leaf 22115293200)) (.node 22639076460 (.leaf 22580878320) (.leaf 22665530160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 23744841120 (.node 23215767120 (.node 23149926800 (.leaf 23124060960) (.leaf 23201658480)) (.node 23356853520 (.leaf 23261348880) (.leaf 23686642980))) (.node 24132828720 (.node 23977633680 (.leaf 23757093360) (.leaf 24013447920)) (.node 24184560400 (.leaf 24171627480) (.leaf 24236292080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 23046463440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 20969237520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6464470320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 25374389040 (.node 25205085360 (.node 25063998960 (.node 24734209500 (.leaf 24676011360) .empty) (.leaf 25159503600)) (.node 25270925680 (.leaf 25219194000) (.leaf 25296791520))) (.node 26072766720 (.node 25781776020 (.leaf 25755322320) (.leaf 25839974160)) (.node 26344358040 (.leaf 26305559280) (.leaf 26357290960))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 27366058720 (.node 26935468560 (.node 26829342540 (.leaf 26771144400) (.leaf 26855796240)) (.node 27236729520 (.leaf 27212225040) (.leaf 27314327040))) (.node 27585918360 (.node 27451614960 (.leaf 27391924560) (.leaf 27565377840)) (.node 27876909060 (.leaf 27702314640) (.leaf 28012704720))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 26538351840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 28866277440 (.node 28478289840 (.node 28426558160 (.leaf 28195287120) (.leaf 28439491080)) (.node 28633484880 (.leaf 28597670640) (.leaf 28845114480))) (.node 29395351440 (.node 29099070000 (.leaf 28924475580) (.leaf 29254265040)) (.node 29564655120 (.leaf 29487057600) (.leaf 29719850160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 30547557040 (.node 29945588400 (.node 29768348610 (.leaf 29760690960) (.leaf 29797447680)) (.node 30495825360 (.leaf 29972042100) (.leaf 30534624120))) (.node 30889782000 (.node 30728617920 (.leaf 30612221640) (.leaf 30815915130)) (.node 31019608620 (.leaf 30961410480) (.leaf 31194203040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 29743726320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 28167899760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 32485143600 (.node 31863481650 (.node 31608056480 (.leaf 31582190640) (.leaf 31659788160)) (.node 32035837680 (.leaf 31892580720) (.leaf 32358165840))) (.node 32707354680 (.node 32629757160 (.leaf 32616824240) (.leaf 32668555920)) (.node 32823750960 (.leaf 32787936720) (.leaf 32911048170))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 33754921200 (.node 33585617520 (.node 33215822640 (.leaf 33035380560) (.leaf 33289336080)) (.node 33677323680 (.leaf 33645371760) (.leaf 33703189520))) (.node 33987713760 (.node 33933992400 (.leaf 33910116240) (.leaf 33958614690)) (.node 34275281040 (.leaf 34220506320) (.leaf 34686091440))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 33015462480 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 35384469120 (.node 34905190320 (.node 34802487720 (.leaf 34789554800) (.leaf 34841286480)) (.node 35080048080 (.leaf 34918884000) (.leaf 35151676560))) (.node 35772456720 (.node 35617261680 (.leaf 35574935760) (.leaf 35764288560)) (.node 35850054240 (.leaf 35824188400) (.leaf 36082846800))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 37225646640 (.node 36858822000 (.node 36548431920 (.leaf 36226103760) (.leaf 36675409680)) (.node 36910553680 (.leaf 36897620760) (.leaf 37014017040))) (.node 37945187280 (.node 37372159440 (.leaf 37324407120) (.leaf 37479602160)) (.node 38518215120 (.leaf 38410772400) (.leaf 38565967440))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 36125172720 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 34737823120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 31426995600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 24443218800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 39807527760 (.node 39341942640 (.node 39214964880 (.node 39031552560 (.leaf 38992753800) .empty) (.leaf 39219420240)) (.node 39725365680 (.leaf 39664270800) (.leaf 39765201840))) (.node 40355274960 (.node 40273112880 (.leaf 40040320320) (.leaf 40315438800)) (.node 40738698000 (.leaf 40505905440) (.leaf 40810326480))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 41615093520 (.node 41100819760 (.node 41049088080 (.leaf 40985184240) (.leaf 41087886840)) (.node 41514673200 (.leaf 41152551440) (.leaf 41562425520))) (.node 42161319200 (.node 41767886160 (.leaf 41669868240) (.leaf 42135453360)) (.node 42601038480 (.leaf 42213050880) (.leaf 42708481200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 40971490560 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43955467920 (.node 43221818640 (.node 43170086960 (.leaf 43066623600) (.leaf 43183019880)) (.node 43532208720 (.leaf 43405230960) (.leaf 43854536880))) (.node 44282318080 (.node 44026892910 (.leaf 43997793840) (.leaf 44230586400)) (.node 44463378960 (.leaf 44308183920) (.leaf 44696171520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 45355750440 (.node 45223017840 (.node 45074459430 (.leaf 45000592560) (.leaf 45161756640)) (.node 45291085840 (.leaf 45278152920) (.leaf 45342817520))) (.node 46122025950 (.node 45944786160 (.leaf 45394549200) (.leaf 46092926880)) (.node 46170524400 (.leaf 46146648240) (.leaf 46325719440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 44928964080 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 42854994000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 47256889680 (.node 46965898980 (.node 46495023120 (.node 46435268880 (.leaf 46403316960) .empty) (.leaf 46791304560)) (.node 47065178160 (.leaf 47045260080) (.leaf 47169592470))) (.node 47450883480 (.node 47373285960 (.leaf 47292703920) (.leaf 47412084720)) (.node 47595497040 (.leaf 47463816400) (.leaf 47695087440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 48438759600 (.node 48188059920 (.node 47877669840 (.leaf 47771483760) (.leaf 48013465500)) (.node 48324996720 (.leaf 48217158990) (.leaf 48420852480))) (.node 49061032020 (.node 48653645040 (.leaf 48498450000) (.leaf 48886437600)) (.node 49352022720 (.leaf 49119230160) (.leaf 49533083600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 47722474800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 50593583040 (.node 50283192960 (.node 50108598540 (.leaf 49584815280) (.leaf 50135052240)) (.node 50399589240 (.leaf 50336914320) (.leaf 50515985520))) (.node 50826375600 (.node 50671180560 (.leaf 50619448880) (.leaf 50685289200)) (.node 51214363200 (.leaf 51156165060) (.leaf 51226615440))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 52145533440 (.node 51654082480 (.node 51602350800 (.leaf 51482970000) (.leaf 51641149560)) (.node 51912740880 (.leaf 51705814160) (.leaf 52067935920))) (.node 52688716080 (.node 52533521040 (.leaf 52203731580) (.leaf 52629025680)) (.node 52766313600 (.leaf 52714581920) (.leaf 52843911120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51447155760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 49546016520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 46377451120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54240666480 (.node 53775081360 (.node 53309496240 (.node 53251298100 (.leaf 53224844400) .empty) (.leaf 53542288800)) (.node 53826813040 (.leaf 53813880120) (.leaf 54007873920))) (.node 54706251600 (.node 54325318320 (.leaf 54298864620) (.leaf 54404990640)) (.node 54835580800 (.leaf 54783849120) (.leaf 54861446640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 55947811920 (.node 55637421840 (.node 55346431140 (.leaf 55034899920) (.leaf 55482226800)) (.node 55896080240 (.leaf 55844348560) (.leaf 55909013160))) (.node 56335799520 (.node 56103006960 (.leaf 56067192720) (.leaf 56314636560)) (.node 56568592080 (.leaf 56393997660) (.leaf 56723787120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 54921137040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58004146200 (.node 57266969760 (.node 57213248400 (.leaf 56956579680) (.leaf 57230213040)) (.node 57441564180 (.leaf 57415110480) (.leaf 57965347440))) (.node 58359304080 (.node 58198140000 (.leaf 58017079120) (.leaf 58285437210)) (.node 58489130700 (.leaf 58430932560) (.leaf 58663725120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 59778678960 (.node 59333003730 (.node 59111403120 (.leaf 59051712720) (.leaf 59129310240)) (.node 59536697220 (.leaf 59362102800) (.leaf 59672492880))) (.node 60086346320 (.node 59855075280 (.leaf 59827687920) (.leaf 59954665680)) (.node 60138078000 (.leaf 60099279240) (.leaf 60176876760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 58896517680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 56864873520 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61146845760 (.node 60504902640 (.node 60380570250 (.leaf 60293273040) (.leaf 60484984560)) (.node 61055139600 (.leaf 60758858160) (.leaf 61114893840))) (.node 61403514480 (.node 61224443280 (.leaf 61172711600) (.leaf 61379638320)) (.node 61457235840 (.leaf 61428136770) (.leaf 61744803120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 62549570160 (.node 62259076880 (.node 62194412280 (.leaf 62155613520) (.leaf 62207345200)) (.node 62388406080 (.leaf 62272009800) (.leaf 62475703290))) (.node 63233810640 (.node 62853991200 (.leaf 62621198640) (.leaf 63086783760)) (.node 63293710480 (.leaf 63241978800) (.leaf 63319576320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 61806424680 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 64483539120 (.node 64144931760 (.node 63695625840 (.leaf 63594694800) (.leaf 64017954000)) (.node 64367142840 (.leaf 64328344080) (.leaf 64380075760))) (.node 65337111840 (.node 64841681520 (.leaf 64695168720) (.leaf 64949124240)) (.node 65414709360 (.leaf 65388843520) (.leaf 65782276560))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66684486960 (.node 66462275880 (.node 66035489520 (.leaf 65987737200) (.leaf 66449342960)) (.node 66564978480 (.leaf 66501074640) (.leaf 66578672160))) (.node 67194887760 (.node 67044257280 (.leaf 66811464720) (.leaf 67133792880)) (.node 67277049840 (.leaf 67234723920) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65880294480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63552368880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60257458800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 53145172080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 38979820880 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 49 59 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (59 * (maximumGapScale / 10) : ℕ) 4423058640 =
      [0, 465585120, 6983776800, 16761064320, 22348085760, 33056543520, 37246809600, 49352022720, 50283192960, 61922820960, 63319576320, 65181916800, 90789098400, 90789098400, 91254683520, 94513779360, 95910534720, 97772875200, 102428726400, 104756652000, 112206013920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 59 4423058640 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 49 59 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 49 59 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 49 59 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 49 59 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 49 59 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 49 59 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 49 59 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 49 59 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 49 59 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 49 59 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 49 59 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 49 59 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 49 59 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 49 59 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 49 59 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 49 59 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 49 59 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 49 59 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 49 59 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 49 59 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 49 59 20 phases = true := by
  decide +kernel

theorem exactSample_49_59 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 49 59 (by decide) 25607181600 4423058640 phases ?_ phasesBound witnessGap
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
