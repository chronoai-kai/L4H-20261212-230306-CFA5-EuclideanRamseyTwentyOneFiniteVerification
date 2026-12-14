import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 399072960 (.node 181060880 (.node 77597520 (.leaf 0) (.leaf 174594420)) (.node 310390080 (.leaf 232792560) (.leaf 349188840))) (.node 532097280 (.node 444422160 (.leaf 439719280) (.leaf 529074000)) (.node 620780160 (.leaf 581981400) (.leaf 698377680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1396755360 (.node 1163962800 (.node 964426320 (.leaf 931170240) (.leaf 972251280)) (.node 1261980720 (.leaf 1230474960) (.leaf 1319157840))) (.node 1629547920 (.node 1474352880 (.leaf 1448487040) (.leaf 1577816240)) (.node 1739097360 (.leaf 1707145440) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 879438560 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2095133040 (.node 1925829360 (.node 1795828320 (.leaf 1756525680) (.leaf 1841177520)) (.node 1978736760 (.leaf 1928852640) (.leaf 2017535520))) (.node 2369006640 (.node 2327925600 (.leaf 2153331180) (.leaf 2361181680)) (.node 2627230320 (.leaf 2560718160) (.leaf 2658736080))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3135852720 (.node 2893278960 (.node 2845242400 (.leaf 2793510720) (.leaf 2871108240)) (.node 3026303280 (.leaf 2974571600) (.leaf 3103900800))) (.node 3237932880 (.node 3153281040 (.leaf 3142699560) (.leaf 3192583680)) (.node 3322584720 (.leaf 3259095840) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2715913200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1745944200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4023985680 (.node 3550086540 (.node 3458632320 (.leaf 3414290880) (.leaf 3491888400)) (.node 3757937040 (.leaf 3724680960) (.leaf 3957473520))) (.node 4267863600 (.node 4190266080 (.leaf 4112668560) (.leaf 4241997760)) (.node 4371326960 (.leaf 4290034320) (.leaf 4423058640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4811046240 (.node 4550036400 (.node 4532608080 (.leaf 4500656160) (.leaf 4539454920)) (.node 4655851200 (.leaf 4634688240) (.leaf 4722363360))) (.node 5121436320 (.node 4888643760 (.leaf 4855387680) (.leaf 4946841900)) (.node 5299454160 (.leaf 5250765520) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4447563120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5844318480 (.node 5664618960 (.node 5509423920 (.leaf 5420741040) (.leaf 5587021440)) (.node 5768082320 (.leaf 5686789680) (.leaf 5819814000))) (.node 5946791760 (.node 5929363440 (.leaf 5897411520) (.leaf 5936210280)) (.node 6052606560 (.leaf 6031443600) (.leaf 6119118720))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6906179280 (.node 6647520880 (.node 6343597260 (.leaf 6252143040) (.leaf 6518191680)) (.node 6750984240 (.leaf 6696209520) (.leaf 6817496400))) (.node 7164837680 (.node 7061374320 (.leaf 6983776800) (.leaf 7083545040)) (.node 7258895280 (.leaf 7216569360) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6207801600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5354228880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3325608000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 7740352620 (.node 7515874080 (.node 7428198960 (.leaf 7343547120) (.leaf 7449361920)) (.node 7633145520 (.leaf 7604556960) (.leaf 7648898400))) (.node 8092964880 (.node 7914947040 (.leaf 7781922720) (.leaf 8044276240)) (.node 8173605440 (.leaf 8147739600) (.leaf 8214251760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8824954320 (.node 8613324720 (.node 8458129680 (.leaf 8380532160) (.leaf 8480300400)) (.node 8729721000 (.leaf 8655650640) (.leaf 8740302480))) (.node 9029900880 (.node 8859810960 (.leaf 8846117280) (.leaf 9001312320)) (.node 9078909840 (.leaf 9045653760) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8302934640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 9719089380 (.node 9544494960 (.node 9441031600 (.leaf 9311702400) (.leaf 9489720240)) (.node 9611007120 (.leaf 9570360800) (.leaf 9699690000))) (.node 10010080080 (.node 9854885040 (.leaf 9777287520) (.leaf 9877055760)) (.node 10126476360 (.leaf 10052406000) (.leaf 10137057840))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 10818727920 (.node 10475665200 (.node 10398067680 (.leaf 10256566320) (.leaf 10442409120)) (.node 10708457760 (.leaf 10575433440) (.leaf 10786055280))) (.node 11007762480 (.node 10941250320 (.leaf 10837786960) (.leaf 10967116160)) (.node 11115844740 (.leaf 11096445360) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 10242872640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9178678080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11539859760 (.node 11449161360 (.node 11273811120 (.leaf 11251640400) (.leaf 11406835440)) (.node 11533813200 (.leaf 11523231720) (.leaf 11536164640))) (.node 11839164480 (.node 11653321680 (.leaf 11639628000) (.leaf 11794823040)) (.node 11972188800 (.leaf 11872420560) (.leaf 11975883920))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12512600100 (.node 12338005680 (.node 12215483280 (.leaf 12182810640) (.leaf 12234542320)) (.node 12420167760 (.leaf 12404517840) (.leaf 12493200720))) (.node 12803590800 (.node 12670566480 (.leaf 12648395760) (.leaf 12761264880)) (.node 12919987080 (.leaf 12845916720) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 12105213120 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 13372639280 (.node 13050077040 (.node 12936615120 (.leaf 12932920000) (.leaf 13036383360)) (.node 13269175920 (.leaf 13191578400) (.leaf 13368944160))) (.node 13734761040 (.node 13579566000 (.leaf 13501968480) (.leaf 13631297680)) (.node 13889956080 (.leaf 13816923120) (.leaf 13909355460))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 14329675360 (.node 14200346160 (.node 14067321840 (.leaf 14045151120) (.leaf 14158020240)) (.node 14316742440 (.leaf 14242672080) (.leaf 14327323920))) (.node 14588333760 (.node 14433138720 (.leaf 14333370480) (.leaf 14510736240)) (.node 14765699520 (.leaf 14665931280) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 14004310320 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 12930568560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 11174042880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7332965640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 15306110820 (.node 15028053040 (.node 14898723840 (.leaf 14821126320) (.leaf 14976321360)) (.node 15213678480 (.leaf 15131516400) (.leaf 15286711440))) (.node 15464077200 (.node 15401065680 (.leaf 15364308960) (.leaf 15441906480)) (.node 15554775600 (.leaf 15480705240) (.leaf 15639427440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 16162454880 (.node 15907491600 (.node 15752296560 (.leaf 15730125840) (.leaf 15829894080)) (.node 15985089120 (.leaf 15980524560) (.leaf 16062686640))) (.node 32668555920 (.node 16217881680 (.leaf 16166150000) (.leaf 16295479200)) (.node 32823750960 (.leaf 32757238800) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 15713497800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 33455616480 (.node 33117804720 (.node 33056543520 (.leaf 33023287440) (.leaf 33108275200)) (.node 33366933600 (.leaf 33289336080) (.leaf 33405732360))) (.node 33547994480 (.node 33522128640 (.leaf 33458639760) (.leaf 33543291600)) (.node 33677323680 (.leaf 33588640800) (.leaf 33721665120))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 34220506320 (.node 33910116240 (.node 33806652880 (.leaf 33782308560) (.leaf 33813119340)) (.node 34065311280 (.leaf 33987713760) (.leaf 34153994160))) (.node 34505030560 (.node 34420042800 (.leaf 34412217840) (.leaf 34453298880)) (.node 34686091440 (.leaf 34514560080) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 33754921200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33015462480 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 34996481520 (.node 34918884000 (.node 34802487720 (.leaf 34770743280) (.leaf 34855395120)) (.node 34944749840 (.leaf 34940046960) (.leaf 34985396160))) (.node 35179063920 (.node 35118420480 (.leaf 35074079040) (.leaf 35151676560)) (.node 35209874700 (.leaf 35203408240) (.leaf 35384469120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 36167498640 (.node 35850054240 (.node 35617261680 (.leaf 35550749520) (.leaf 35816798160)) (.node 36082846800 (.leaf 35927651760) (.leaf 36160444320))) (.node 36315639360 (.node 36252150480 (.leaf 36199243080) (.leaf 36303387120)) (.node 36341505200 (.leaf 36336802320) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 35462066640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 36781224480 (.node 36548431920 (.node 36470834400 (.leaf 36393236880) (.leaf 36515175840)) (.node 36600163600 (.leaf 36575819280) (.leaf 36606630060))) (.node 37213553520 (.node 36947504880 (.leaf 36858822000) (.leaf 37014017040)) (.node 37324407120 (.leaf 37246809600) (.leaf 37342665360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 37789992240 (.node 37700142480 (.node 37595998440 (.leaf 37564254000) (.leaf 37648905840)) (.node 37738260560 (.leaf 37712394720) (.leaf 37778906880))) (.node 37972574640 (.node 37911931200 (.leaf 37867589760) (.leaf 37945187280)) (.node 38003385420 (.leaf 37996918960) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 37479602160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 36382151520 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 34763688960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 38721162480 (.node 38410772400 (.node 38255577360 (.leaf 38177979840) (.leaf 38344260240)) (.node 38610308880 (.leaf 38436638240) (.leaf 38643564960))) (.node 38992753800 (.node 38876357520 (.leaf 38739420720) (.leaf 38961009360)) (.node 39045661200 (.leaf 39031552560) (.leaf 39109150080))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 39574735200 (.node 39341942640 (.node 39264345120 (.leaf 39186747600) (.leaf 39308686560)) (.node 39441710880 (.leaf 39393674320) (.leaf 39488969520))) (.node 40007064240 (.node 39833393600 (.leaf 39807527760) (.leaf 39982122180)) (.node 40117917840 (.leaf 40040320320) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 39135015920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 40583502960 (.node 40428307920 (.node 40357764720 (.leaf 40273112880) (.leaf 40389509160)) (.node 40505905440 (.leaf 40442416560) (.leaf 40531771280))) (.node 40790429680 (.node 40705441920 (.leaf 40661100480) (.leaf 40738698000)) (.node 40885724880 (.leaf 40838466240) (.leaf 40903022160))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 41669868240 (.node 41403819600 (.node 41230148960 (.leaf 41204283120) (.leaf 41378877540)) (.node 41514673200 (.leaf 41437075680) (.leaf 41532931440))) (.node 41825063280 (.node 41786264520 (.leaf 41754520080) (.leaf 41799197440)) (.node 41902660800 (.leaf 41839171920) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 40971490560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 40136176080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 42601038480 (.node 42135453360 (.node 42057855840 (.leaf 41980258320) (.leaf 42102197280)) (.node 42299777520 (.leaf 42235221600) (.leaf 42368245920))) (.node 42911428560 (.node 42775632900 (.leaf 42674551920) (.leaf 42800574960)) (.node 43151275440 (.leaf 43066623600) (.leaf 43183019880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 43765001280 (.node 43454611200 (.node 43299416160 (.leaf 43221818640) (.leaf 43325282000)) (.node 43631976960 (.leaf 43532208720) (.leaf 43696532880))) (.node 44197330320 (.node 44071307280 (.leaf 43997793840) (.leaf 44172388260)) (.node 44463378960 (.leaf 44308183920) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 43195952800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 45028732320 (.node 44696171520 (.node 44592708160 (.leaf 44579775240) (.leaf 44618574000)) (.node 44851366560 (.leaf 44722037360) (.leaf 44928964080))) (.node 45569143620 (.node 45161756640 (.leaf 45093288240) (.leaf 45394549200)) (.node 45601475920 (.leaf 45594085680) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 46092926880 (.node 45860134320 (.node 45743738040 (.leaf 45704939280) (.leaf 45775482480)) (.node 45976530600 (.leaf 45944786160) (.leaf 46015329360))) (.node 46325719440 (.node 46126182960 (.leaf 46118792720) (.leaf 46248121920)) (.node 46558512000 (.leaf 46425487680) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 45627341760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 44548030800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 41928526640 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 38044955520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 14769394640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 26 3 13967553600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (26 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 12105213120 =
      [0, 931170240, 2095133040, 2095133040, 16062686640, 16062686640, 17925027120, 23279256000, 23279256000, 24443218800, 24443218800, 27236729520, 33522128640, 40040320320, 40040320320, 43066623600, 47722474800, 51214363200, 51214363200, 56801384640, 56801384640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 26 3 12105213120 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 26 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 26 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 26 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 26 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 26 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 26 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 26 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 26 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 26 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 26 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 26 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 26 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 26 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 26 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 26 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 26 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 26 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 26 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 26 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 26 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 26 3 20 phases = true := by
  decide +kernel

theorem exactSample_26_3 :
    ramseyMaxGap ((26 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 26 3 (by decide) 13967553600 12105213120 phases ?_ phasesBound witnessGap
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
