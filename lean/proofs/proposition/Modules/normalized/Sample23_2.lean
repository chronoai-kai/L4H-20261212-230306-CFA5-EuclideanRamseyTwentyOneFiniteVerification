import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 258658400 (.node 174594420 (.node 155195040 (.leaf 0) .empty) (.leaf 199536480)) (.node 322328160 (.leaf 299304720) (.leaf 349188840))) (.node 665121600 (.node 602521920 (.leaf 543182640) (.leaf 620780160)) (.node 716284800 (.leaf 698377680) (.leaf 727476750))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1253498400 (.node 1105764660 (.node 931170240 (.node 888844320 (.leaf 864658080) .empty) (.leaf 1100473920)) (.node 1189828640 (.leaf 1130706720) (.leaf 1230474960))) (.node 1494773280 (.node 1396755360 (.leaf 1280359080) (.leaf 1474352880)) (.node 1551950400 (.leaf 1533692160) (.leaf 1596291840))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 827706880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2031644160 (.node 1820014560 (.node 1758877120 (.node 1658646990 (.leaf 1655413760) .empty) (.leaf 1795828320)) (.node 1889727840 (.leaf 1862340480) (.leaf 2017535520))) (.node 2161645200 (.node 2095133040 (.leaf 2036934900) (.leaf 2120998880)) (.node 2211529320 (.leaf 2184668640) (.leaf 2327925600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2726998560 (.node 2578625280 (.node 2483120640 (.leaf 2425943520) (.leaf 2527462080)) (.node 2589817230 (.leaf 2586584000) (.leaf 2638315680))) (.node 2948705760 (.node 2793510720 (.leaf 2751184800) (.leaf 2820898080)) (.node 2968105140 (.leaf 2962814400) (.leaf 3026303280))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2405523120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1647455040 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3517754240 (.node 3336693360 (.node 3192583680 (.node 3142699560 (.leaf 3092815440) .empty) (.leaf 3259095840)) (.node 3458632320 (.leaf 3414290880) (.leaf 3509795520))) (.node 3724680960 (.node 3658168800 (.leaf 3569485920) (.leaf 3682355040)) (.node 3879876000 (.leaf 3752068320) (.leaf 3893984640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4345461120 (.node 4123753920 (.node 4023985680 (.node 3983339360 (.leaf 3957473520) .empty) (.leaf 4073869800)) (.node 4267863600 (.leaf 4190266080) (.leaf 4312788480))) (.node 4589339040 (.node 4440965760 (.leaf 4389802560) (.leaf 4500656160)) (.node 4629985360 (.leaf 4613525280) (.leaf 4655851200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3903752160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5054924160 (.node 4914509600 (.node 4834922400 (.node 4825154880 (.leaf 4811046240) .empty) (.leaf 4888643760)) (.node 5005040040 (.leaf 4955155920) (.leaf 5039274240))) (.node 5243958720 (.node 5179634460 (.leaf 5121436320) (.leaf 5199033840)) (.node 5372136000 (.leaf 5276631360) (.leaf 5431826400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 5845679840 (.node 5742216480 (.node 5561155600 (.leaf 5557922370) (.leaf 5587021440)) (.node 5766092640 (.leaf 5756325120) (.leaf 5819814000))) (.node 5986094400 (.node 5967954720 (.leaf 5936210280) (.leaf 5970444480)) (.node 6110804700 (.leaf 6052606560) (.leaf 6130204080))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 5520509280 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 4683238560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3052169120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 6697262880 (.node 6492325840 (.node 6451679520 (.node 6362996640 (.leaf 6303306240) .empty) (.leaf 6489092610)) (.node 6673386720 (.leaf 6518191680) (.leaf 6687495360))) (.node 6899124960 (.node 6776850080 (.leaf 6750984240) (.leaf 6867380520)) (.node 6917264640 (.leaf 6901614720) (.leaf 6983776800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 7604556960 (.node 7382849760 (.node 7138971840 (.node 7130803680 (.leaf 7041974940) .empty) (.leaf 7294166880)) (.node 7449361920 (.leaf 7420262850) (.leaf 7582386240))) (.node 7708020320 (.node 7628433120 (.leaf 7618665600) (.leaf 7682154480)) (.node 7830295200 (.leaf 7798550760) (.leaf 7832784960))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7017032880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 8351433090 (.node 8061973920 (.node 7973145180 (.node 7948203120 (.leaf 7914947040) .empty) (.leaf 8022389760)) (.node 8188820640 (.leaf 8070142080) (.leaf 8314020000))) (.node 8549835840 (.node 8513556480 (.leaf 8380532160) (.leaf 8535727200)) (.node 8613324720 (.leaf 8559603360) (.leaf 8729721000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 9119990880 (.node 8904315420 (.node 8846117280 (.leaf 8779605120) (.leaf 8879373360)) (.node 9001312320 (.leaf 8953560000) (.leaf 9078909840))) (.node 9311702400 (.node 9272903640 (.leaf 9245190240) (.leaf 9282603330)) (.node 9428098680 (.leaf 9363434080) (.leaf 9444726720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 8761465440 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 7848434880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 9884730240 (.node 9692635680 (.node 9544494960 (.node 9490773600 (.leaf 9481006080) .empty) (.leaf 9660891240)) (.node 9810543600 (.leaf 9777287520) (.leaf 9835485660))) (.node 10051161120 (.node 9948818880 (.leaf 9932482560) (.leaf 10010080080)) (.node 10204073880 (.leaf 10176360480) (.leaf 10242872640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 10708457760 (.node 10475665200 (.node 10398067680 (.leaf 10375896960) (.leaf 10421943840)) (.node 10592061480 (.leaf 10579128560) (.leaf 10623805920))) (.node 10835435520 (.node 10766655900 (.leaf 10741713840) (.leaf 10815900480)) (.node 10863652800 (.leaf 10841482080) (.leaf 10879989120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 10294604320 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 11406835440 (.node 11225774560 (.node 11135244120 (.node 11107530720 (.leaf 10982331360) .empty) (.leaf 11174042880)) (.node 11329237920 (.leaf 11307067200) (.leaf 11338367040))) (.node 11639628000 (.node 11523231720 (.leaf 11510298800) (.leaf 11554976160)) (.node 11697826140 (.leaf 11672884080) (.leaf 11747070720))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 12156944800 (.node 12038700960 (.node 11794823040 (.leaf 11772652320) (.leaf 11872420560)) (.node 12105213120 (.leaf 12066414360) (.leaf 12141027360))) (.node 12269537280 (.node 12250708470 (.leaf 12238237440) (.leaf 12260408160)) (.node 12486146400 (.leaf 12441469040) (.leaf 12570798240))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 11766605760 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 10941250320 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 9466897440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6207801600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 13036383360 (.node 12725993280 (.node 12697776000 (.node 12678240960 (.leaf 12628996380) .empty) (.leaf 12703822560)) (.node 12803590800 (.leaf 12766834080) (.leaf 12997584600))) (.node 13181878710 (.node 13088115040 (.leaf 13072197600) (.leaf 13169407680)) (.node 13200707520 (.leaf 13191578400) (.leaf 13346773440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 13734761040 (.node 13628946240 (.node 13560166620 (.node 13553700160 (.leaf 13501968480) .empty) (.leaf 13609411200)) (.node 13657163520 (.leaf 13634992800) (.leaf 13698004320))) (.node 14019285280 (.node 13967553600 (.leaf 13928754840) (.leaf 14003367840)) (.node 14113048950 (.leaf 14100577920) (.leaf 14122748640))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 13417316640 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 14566163040 (.node 14487913440 (.node 14433138720 (.node 14348486880 (.leaf 14277943680) .empty) (.leaf 14484870400)) (.node 14540581440 (.leaf 14491336860) (.leaf 14560116480))) (.node 14859925080 (.node 14665931280 (.leaf 14588333760) (.leaf 14782327560)) (.node 14934538080 (.leaf 14898723840) (.leaf 14950455520))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 15419083680 (.node 15231284640 (.node 15053918880 (.leaf 15044219190) (.leaf 15209113920)) (.node 15364308960 (.leaf 15312577280) (.leaf 15416040640))) (.node 15519504000 (.node 15491286720 (.leaf 15422507100) (.leaf 15497333280)) (.node 15597101520 (.leaf 15584849280) (.leaf 15702916320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 15031748160 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 14131877760 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 16259664960 (.node 15975389430 (.node 15881625760 (.node 15865708320 (.leaf 15829894080) .empty) (.leaf 15962918400)) (.node 16162454880 (.leaf 16140284160) (.leaf 16243747520))) (.node 16422456960 (.node 16350253920 (.leaf 16295479200) (.leaf 16353677340)) (.node 16450674240 (.leaf 16428503520) (.leaf 16516019520))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 17093625120 (.node 16812796000 (.node 16761064320 (.node 16722265560 (.leaf 16634086560) .empty) (.leaf 16796878560)) (.node 16916259360 (.leaf 16894088640) (.leaf 17071454400))) (.node 17281424160 (.node 17190835200 (.leaf 17174917760) (.leaf 17226649440)) (.node 17459442000 (.leaf 17353627200) (.leaf 34961209920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 16528271760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 35310955680 (.node 35172839520 (.node 35133769440 (.node 35122577490 (.leaf 35022347360) .empty) (.leaf 35151676560)) (.node 35247532320 (.leaf 35184932640) (.leaf 35306871600))) (.node 35550749520 (.node 35500865400 (.leaf 35384469120) (.leaf 35527726080)) (.node 35650517760 (.leaf 35591395840) (.leaf 35675459820))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 36116102880 (.node 36044048040 (.node 35892380160 (.leaf 35850054240) (.leaf 35953517600)) (.node 36082846800 (.leaf 36053747730) (.leaf 36104009760))) (.node 36242125920 (.node 36199243080 (.leaf 36178702560) (.leaf 36238041840)) (.node 36432035640 (.leaf 36315639360) (.leaf 36458896320))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 35694859200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 34985396160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 15791095320 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 36975218280 (.node 36781224480 (.node 36606630060 (.node 36581688000 (.leaf 36534738240) .empty) (.leaf 36626029440)) (.node 36852852960 (.leaf 36823550400) (.leaf 36884687840))) (.node 37169212080 (.node 37035180000 (.leaf 37014017040) (.leaf 37047273120)) (.node 37350272960 (.leaf 37246809600) (.leaf 37363205880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 37784023200 (.node 37557199680 (.node 37512858240 (.node 37465908480 (.leaf 37453736320) .empty) (.leaf 37537800300)) (.node 37712394720 (.leaf 37612626480) (.leaf 37754720640))) (.node 37966350240 (.node 37906388520 (.leaf 37815858080) (.leaf 37945187280)) (.node 38100382320 (.leaf 37978443360) (.leaf 38128970880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 37390066560 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 38543796720 (.node 38397078720 (.node 38321236800 (.node 38294376120 (.leaf 38281443200) .empty) (.leaf 38333174880)) (.node 38468970540 (.leaf 38444028480) (.leaf 38488369920))) (.node 38747028320 (.node 38685890880 (.leaf 38643564960) (.leaf 38715193440)) (.node 38876357520 (.leaf 38837558760) (.leaf 38897520480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 39328248960 (.node 39109150080 (.node 39031552560 (.leaf 39021852870) (.leaf 39060141120)) (.node 39252407040 (.leaf 39212613440) (.leaf 39264345120))) (.node 39474966960 (.node 39400140780 (.leaf 39375198720) (.leaf 39419540160)) (.node 39646363680 (.leaf 39574735200) (.leaf 39678198560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38909613600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 38177979840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40324844560 (.node 39953023110 (.node 39828690720 (.node 39807527760 (.leaf 39768729000) .empty) (.leaf 39840783840)) (.node 40040320320 (.leaf 39962722800) (.leaf 40195515360))) (.node 40577533920 (.node 40406137200 (.leaf 40331311020) (.leaf 40505905440)) (.node 40615454880 (.leaf 40609368800) (.leaf 40699899240))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 41256014800 (.node 40893893040 (.node 40771954080 (.leaf 40759860960) (.leaf 40884193350)) (.node 40971490560 (.leaf 40946986080) (.leaf 41126685600))) (.node 41508704160 (.node 41337307440 (.leaf 41262481260) (.leaf 41437075680)) (.node 41546625120 (.leaf 41540539040) (.leaf 41553471960))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 40738698000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 42187185040 (.node 41825063280 (.node 41703124320 (.node 41691031200 (.leaf 41669868240) .empty) (.leaf 41815363590)) (.node 41902660800 (.leaf 41878156320) (.leaf 42057855840))) (.node 42439874400 (.node 42268477680 (.leaf 42193651500) (.leaf 42368245920)) (.node 42477795360 (.leaf 42471709280) (.leaf 42562239720))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 43299416160 (.node 42833831040 (.node 42634294560 (.leaf 42622201440) (.leaf 42746533830)) (.node 43124821740 (.leaf 42989026080) (.leaf 43199647920))) (.node 43532208720 (.node 43402879520 (.leaf 43371044640) (.leaf 43493409960)) (.node 43765001280 (.leaf 43553371680) (.leaf 44230586400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 42601038480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 41631069480 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 39684284640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 36522566080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 12604054320 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 23 2 10475665200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 13734761040 =
      [0, 6750984240, 6750984240, 7914947040, 8147739600, 10475665200, 10475665200, 20951330400, 20951330400, 24210426240, 26771144400, 30263032800, 30263032800, 35850054240, 35850054240, 37712394720, 39341942640, 41669868240, 44696171520, 52843911120, 52843911120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 2 13734761040 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 23 2 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 23 2 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 23 2 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 23 2 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 23 2 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 23 2 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 23 2 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 23 2 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 23 2 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 23 2 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 23 2 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 23 2 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 23 2 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 23 2 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 23 2 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 23 2 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 23 2 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 23 2 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 23 2 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 23 2 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 23 2 20 phases = true := by
  decide +kernel

theorem exactSample_23_2 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 23 2 (by decide) 10475665200 13734761040 phases ?_ phasesBound witnessGap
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
