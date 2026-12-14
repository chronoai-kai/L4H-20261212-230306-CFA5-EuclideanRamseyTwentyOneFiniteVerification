import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 387987600 (.node 299304720 (.node 232792560 (.leaf 77597520) .empty) (.leaf 336255920)) (.node 483492240 (.leaf 465585120) (.leaf 543182640))) (.node 740703600 (.node 640179540 (.leaf 598609440) (.leaf 698377680)) (.node 1030938480 (.leaf 931170240) (.leaf 1036985040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1330243200 (.node 1307219760 (.leaf 1280359080) (.leaf 1319157840)) (.node 1338557220 (.leaf 1333266480) (.leaf 1396755360))) (.node 1948106160 (.node 1836474640 (.leaf 1784742960) (.leaf 1862340480)) (.node 2043401360 (.leaf 2036934900) (.leaf 2061876960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1086365280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2793510720 (.node 2560718160 (.node 2361181680 (.node 2327925600 (.leaf 2130947280) .empty) (.leaf 2483120640)) (.node 2726998560 (.leaf 2586584000) (.leaf 2735312580))) (.node 3092815440 (.node 2954674800 (.leaf 2941651440) (.leaf 3026303280)) (.node 3181498320 (.leaf 3129766640) (.leaf 3237932880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3824449200 (.node 3534214320 (.node 3458632320 (.leaf 3433690260) (.leaf 3491888400)) (.node 3724680960 (.leaf 3687924240) (.leaf 3778402320))) (.node 4086802720 (.node 3879876000 (.leaf 3830495760) (.leaf 3957473520)) (.node 4112668560 (.leaf 4100730480) (.leaf 4190266080))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3336693360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2095133040 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5121436320 (.node 4855387680 (.node 4629985360 (.node 4578253680 (.leaf 4556082960) .empty) (.leaf 4836912080)) (.node 4924458000 (.leaf 4888643760) (.leaf 5043838800))) (.node 5483558080 (.node 5354228880 (.leaf 5276631360) (.leaf 5438880720)) (.node 5735162160 (.leaf 5587021440) (.leaf 5748185520))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6518191680 (.node 6130204080 (.node 6031443600 (.leaf 5886326160) (.leaf 6113867760)) (.node 6285399120 (.leaf 6252143040) (.leaf 6337130800))) (.node 6983776800 (.node 6595789200 (.leaf 6571913040) (.leaf 6617959920)) (.node 14083949880 (.leaf 14034065760) (.leaf 14200346160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5819814000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14898723840 (.node 14445390960 (.node 14399882640 (.leaf 14307788880) (.leaf 14433138720)) (.node 14765699520 (.leaf 14665931280) (.leaf 14782327560))) (.node 15364308960 (.node 14976321360 (.leaf 14924589680) (.leaf 15131516400)) (.node 15480705240 (.leaf 15427797840) (.leaf 15597101520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16179082920 (.node 15907491600 (.node 15778162400 (.leaf 15724079280) (.leaf 15863150160)) (.node 15985089120 (.leaf 15955243920) (.leaf 16162454880))) (.node 16295479200 (.node 16217881680 (.leaf 16185209040) (.leaf 16277572080)) (.node 16424808400 (.leaf 16373076720) (.leaf 16631735120))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15674699040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 14277943680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4423058640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17381844480 (.node 17149051920 (.node 17071454400 (.node 16894088640 (.leaf 16877460600) .empty) (.leaf 17101299600)) (.node 17278381120 (.leaf 17193393360) (.leaf 17332464240))) (.node 17628745680 (.node 17559210240 (.leaf 17459442000) (.leaf 17575838280)) (.node 17925027120 (.leaf 17692234560) (.leaf 18080222160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18656660880 (.node 18290844000 (.node 18221308560 (.leaf 18157819680) (.leaf 18274215960)) (.node 18468209760 (.leaf 18390612240) (.leaf 18611152560))) (.node 18856197360 (.node 18748754640 (.leaf 18675136480) (.leaf 18778599840)) (.node 19022477760 (.leaf 18972593640) (.leaf 19166587440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18131953840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19687599360 (.node 19554575040 (.node 19425245840 (.leaf 19388294640) (.leaf 19476977520)) (.node 19632172560 (.leaf 19572482160) (.leaf 19670971320))) (.node 20125974960 (.node 19942562640 (.leaf 19829693520) (.leaf 20020160160)) (.node 20350970640 (.leaf 20175355200) (.leaf 20369349000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20925464560 (.node 20427547140 (.node 20419233120 (.leaf 20408147760) (.leaf 20422256400)) (.node 20718537840 (.leaf 20485745280) (.leaf 20873732880))) (.node 21184122960 (.node 21067726680 (.leaf 20951330400) (.leaf 21125924820)) (.node 21416915520 (.leaf 21219937200) (.leaf 21450171600))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20396209680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19321782480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22270488240 (.node 21882500640 (.node 21815988480 (.node 21675573920 (.leaf 21649708080) .empty) (.leaf 21824302500)) (.node 22181805360 (.leaf 22043664720) (.leaf 22218756560))) (.node 22425683280 (.node 22348085760 (.leaf 22326922800) (.leaf 22365992880)) (.node 22547622240 (.leaf 22522680180) (.leaf 22580878320))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 23189720400 (.node 22919485680 (.node 22813670880 (.leaf 22776914160) (.leaf 22913439120)) (.node 23046463440 (.leaf 22968865920) (.leaf 23072329280))) (.node 23279256000 (.node 23212743840 (.leaf 23201658480) (.leaf 23221057860)) (.node 23645072880 (.leaf 23512048560) (.leaf 23718975280))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 22623204240 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24443218800 (.node 24132828720 (.node 23977633680 (.leaf 23944377600) (.leaf 24013447920)) (.node 24243682320 (.leaf 24210426240) (.leaf 24365621280))) (.node 24676011360 (.node 24527870640 (.leaf 24516732240) (.leaf 24572548000)) (.node 24837175440 (.leaf 24824152080) (.leaf 24908803920))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25660902960 (.node 25374389040 (.node 25219194000 (.leaf 25120433520) (.leaf 25341132960)) (.node 25426120720 (.leaf 25416714960) (.leaf 25607181600))) (.node 26438583600 (.node 25706949840 (.leaf 25684779120) (.leaf 26072766720)) (.node 26484630480 (.leaf 26460754320) (.leaf 26719412720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24975316080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23925902000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21572110560 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16761064320 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 27617662800 (.node 27236729520 (.node 27025099920 (.node 26942675760 (.leaf 26926339440) .empty) (.leaf 27170217360)) (.node 27321381360 (.leaf 27308358000) (.leaf 27469522080))) (.node 28132085520 (.node 27935107200 (.leaf 27702314640) (.leaf 28012704720)) (.node 28201155840 (.leaf 28167899760) (.leaf 28219631440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 29176667520 (.node 28633484880 (.node 28478289840 (.leaf 28454413680) (.leaf 28500460560)) (.node 28866277440 (.leaf 28682493840) (.leaf 28969740800))) (.node 29512923440 (.node 29278141200 (.leaf 29232094320) (.leaf 29331862560)) (.node 29564655120 (.leaf 29522329200) (.leaf 29597911200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 28426558160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 30329544960 (.node 30101868720 (.node 29963728080 (.leaf 29818610640) (.leaf 30030240240)) (.node 30263032800 (.leaf 30114892080) (.leaf 30321230940))) (.node 30695361840 (.node 30495825360 (.leaf 30469959520) (.leaf 30573422880)) (.node 30925596240 (.leaf 30728617920) (.leaf 30961410480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 31659788160 (.node 31194203040 (.node 31019608620 (.leaf 31013142160) (.leaf 31108437360)) (.node 31271800560 (.leaf 31220068880) (.leaf 31426995600))) (.node 31737385680 (.node 31723277040 (.leaf 31717986300) (.leaf 31726300320)) (.node 31866714880 (.leaf 31749323760) (.leaf 31892580720))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 30994666560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 29719850160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 32573051280 (.node 32358165840 (.node 32125373280 (.node 32025605040 (.leaf 32019558480) .empty) (.leaf 32315839920)) (.node 32474562120 (.leaf 32416363980) (.leaf 32513360880))) (.node 32720287600 (.node 32612121360 (.leaf 32590958400) (.leaf 32668555920)) (.node 32823750960 (.leaf 32757238800) (.leaf 32848255440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 33488872560 (.node 33172939800 (.node 33114741660 (.leaf 33056543520) (.leaf 33123055680)) (.node 33366933600 (.leaf 33289336080) (.leaf 33396778800))) (.node 33871317480 (.node 33754921200 (.leaf 33522128640) (.leaf 33854689440)) (.node 34013579600 (.leaf 33987713760) (.leaf 34065311280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 32978946000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 34867152320 (.node 34569695160 (.node 34519811040 (.leaf 34516787760) (.leaf 34542834480)) (.node 34763688960 (.leaf 34686091440) (.leaf 34813069200))) (.node 35251444800 (.node 34996481520 (.leaf 34952140080) (.leaf 35074079040)) (.node 35274198960 (.leaf 35268072840) (.leaf 35306871600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 35966450520 (.node 35550749520 (.node 35462066640 (.leaf 35384469120) (.leaf 35513798320)) (.node 35772456720 (.leaf 35720725040) (.leaf 35850054240))) (.node 36238041840 (.node 36160444320 (.leaf 35983078560) (.leaf 36190289520)) (.node 36282383280 (.leaf 36263907680) (.leaf 36470834400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 35366562000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 34220506320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 31970178240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 37310298480 (.node 37014017040 (.node 36717735600 (.node 36664828200 (.leaf 36648200160) .empty) (.leaf 36781224480)) (.node 37220943760 (.leaf 37169212080) (.leaf 37246809600))) (.node 37557199680 (.node 37379833920 (.leaf 37363205880) (.leaf 37479602160)) (.node 37764126400 (.leaf 37745650800) (.leaf 37837744560))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 38565967440 (.node 38255577360 (.node 38061583560 (.leaf 37945187280) (.leaf 38177979840)) (.node 38477284560 (.leaf 38307309040) (.leaf 38514235760))) (.node 38759961240 (.node 38661472080 (.leaf 38643564960) (.leaf 38721162480)) (.node 38918683440 (.leaf 38776589280) (.leaf 39031552560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 37867589760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 39807527760 (.node 39458338920 (.node 39264345120 (.leaf 39214964880) (.leaf 39439960560)) (.node 39508223040 (.leaf 39485199600) (.leaf 39511246320))) (.node 40156716600 (.node 40014454480 (.leaf 39962722800) (.leaf 40040320320)) (.node 40214914740 (.leaf 40173344640) (.leaf 40273112880))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 40913292420 (.node 40661100480 (.node 40539161520 (.leaf 40505905440) (.leaf 40631255280)) (.node 40855094280 (.leaf 40738698000) (.leaf 40904978400))) (.node 41204283120 (.node 41049088080 (.leaf 40971490560) (.leaf 41179778640)) (.node 41307746480 (.leaf 41270795280) (.leaf 41359478160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 40308927120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 39109150080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 42002429040 (.node 41636612160 (.node 41514673200 (.node 41454982800 (.leaf 41437075680) .empty) (.leaf 41611670100)) (.node 41712194160 (.leaf 41669868240) (.leaf 41902660800))) (.node 42161319200 (.node 42057855840 (.leaf 42008475600) (.leaf 42135453360)) (.node 42290648400 (.leaf 42278710320) (.leaf 42301733760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 43066623600 (.node 42807965200 (.node 42601038480 (.leaf 42368245920) (.leaf 42756233520)) (.node 43014891920 (.leaf 43008425460) (.leaf 43033367520))) (.node 43454611200 (.node 43299416160 (.leaf 43102437840) (.leaf 43332672240)) (.node 43605722160 (.leaf 43532208720) (.leaf 43661537920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 42310047780 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 44463378960 (.node 44064306000 (.node 43926165360 (.leaf 43913142000) (.leaf 43997793840)) (.node 44308183920 (.leaf 44209423440) (.leaf 44430122880))) (.node 44749892880 (.node 44515110640 (.leaf 44505704880) (.leaf 44696171520)) (.node 44851366560 (.leaf 44795939760) (.leaf 45058293280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 46015329360 (.node 45573620400 (.node 45527573520 (.leaf 45345540240) (.leaf 45549744240)) (.node 45826878240 (.leaf 45808402640) (.leaf 45860134320))) (.node 46325719440 (.node 46114089840 (.leaf 46092926880) (.leaf 46259207280)) (.node 46410371280 (.leaf 46397347920) (.leaf 46558512000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 45161756640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 43765001280 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 41415912720 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 36548431920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 26771144400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 41 18623404800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (41 * (maximumGapScale / 10) : ℕ) 46558512000 =
      [0, 0, 3491888400, 3491888400, 4655851200, 10242872640, 10242872640, 11872420560, 11872420560, 23046463440, 23046463440, 27003936960, 27003936960, 45627341760, 45627341760, 56801384640, 56801384640, 74260826640, 74260826640, 77054337360, 77054337360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 41 46558512000 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 41 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 41 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 41 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 41 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 41 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 41 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 41 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 41 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 41 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 41 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 41 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 41 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 41 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 41 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 41 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 41 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 41 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 41 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 41 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 41 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 41 20 phases = true := by
  decide +kernel

theorem exactSample_34_41 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((41 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 41 (by decide) 18623404800 46558512000 phases ?_ phasesBound witnessGap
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
