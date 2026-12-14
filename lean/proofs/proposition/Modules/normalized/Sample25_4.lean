import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 686125440 (.node 299304720 (.node 42325920 (.node 38798760 (.leaf 0) .empty) (.leaf 214885440)) (.node 387987600 (.leaf 338607360) (.leaf 465585120))) (.node 775975200 (.node 724243520 (.leaf 698377680) (.leaf 731633760)) (.node 827706880 (.leaf 798145920) (.leaf 931170240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1513151640 (.node 1325126880 (.node 1287205920 (.node 1163962800 (.leaf 985944960) .empty) (.leaf 1312103520)) (.node 1396755360 (.leaf 1338557220) (.leaf 1425854430))) (.node 1707145440 (.node 1608384960 (.leaf 1551950400) (.leaf 1662804000)) (.node 1729316160 (.leaf 1719083520) (.leaf 1745944200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 966984480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2327925600 (.node 2077225920 (.node 1901139240 (.node 1886844960 (.leaf 1862340480) .empty) (.leaf 1904666400)) (.node 2161645200 (.leaf 2146864720) (.leaf 2250328080))) (.node 2586584000 (.node 2547024480 (.leaf 2527462080) (.leaf 2560718160)) (.node 2638315680 (.leaf 2593974240) (.leaf 2660486400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3288194910 (.node 3113600490 (.node 2848285440 (.node 2829324960 (.leaf 2793510720) .empty) (.leaf 3026303280)) (.node 3200897700 (.leaf 3174444000) (.leaf 3259095840))) (.node 3525144480 (.node 3466022560 (.leaf 3375492120) (.leaf 3470725440)) (.node 3581424000 (.leaf 3569485920) (.leaf 3591656640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2690047360 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1795828320 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4190266080 (.node 3939566400 (.node 3767006880 (.node 3763479720 (.leaf 3749185440) .empty) (.leaf 3879876000)) (.node 4023985680 (.leaf 4009205200) (.leaf 4112668560))) (.node 4423058640 (.node 4389802560 (.leaf 4345461120) (.leaf 4409364960)) (.node 4456314720 (.leaf 4448924480) (.leaf 4500656160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5036784480 (.node 4740503040 (.node 4691665440 (.node 4655851200 (.leaf 4552387840) .empty) (.leaf 4710625920)) (.node 4949904960 (.leaf 4888643760) (.leaf 4975940970))) (.node 5328363040 (.node 5121436320 (.leaf 5063238180) (.leaf 5237832600)) (.node 5380094720 (.leaf 5333065920) (.leaf 5387484960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4522826880 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5970444480 (.node 5742216480 (.node 5625820200 (.node 5587021440 (.leaf 5443764480) .empty) (.leaf 5629347360)) (.node 5871545680 (.leaf 5801906880) (.leaf 5886326160))) (.node 6252143040 (.node 6195863520 (.leaf 6052606560) (.leaf 6207801600)) (.node 6285399120 (.leaf 6271705440) (.leaf 6311264960))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6812245440 (.node 6554005920 (.node 6385167360 (.leaf 6362996640) (.leaf 6518191680)) (.node 6602843520 (.leaf 6576389820) (.leaf 6750984240))) (.node 6983776800 (.node 6899124960 (.leaf 6838281450) (.leaf 6925578660)) (.node 7138971840 (.leaf 7100173080) (.leaf 7190703520))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6318655200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5431826400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3724680960 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 7748666640 (.node 7449361920 (.node 7294166880 (.node 7249825440 (.leaf 7242435200) .empty) (.leaf 7306104960)) (.node 7565758200 (.leaf 7488160680) (.leaf 7604556960))) (.node 7914947040 (.node 7832784960 (.leaf 7759752000) (.leaf 7876148280)) (.node 8058204000 (.leaf 8012964960) (.leaf 8070142080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8438730300 (.node 8225337120 (.node 8173605440 (.node 8147739600 (.leaf 8134045920) .empty) (.leaf 8180995680)) (.node 8380532160 (.leaf 8247507840) (.leaf 8416346400))) (.node 8761465440 (.node 8613324720 (.leaf 8465184000) (.leaf 8700621930)) (.node 8846117280 (.leaf 8787919140) (.leaf 8962513560))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 8114483520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 9350501160 (.node 9112165920 (.node 9057746880 (.node 9053044000 (.leaf 9045653760) .empty) (.leaf 9104775680)) (.node 9168445440 (.leaf 9156507360) (.leaf 9311702400))) (.node 9695125440 (.node 9466897440 (.leaf 9393864480) (.leaf 9622092480)) (.node 9777287520 (.leaf 9738488760) (.leaf 9875305440))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 10242872640 (.node 10043336160 (.node 10031243040 (.node 9976824000 (.leaf 9932482560) .empty) (.leaf 10035945920)) (.node 10109848320 (.leaf 10087677600) (.leaf 10126476360))) (.node 10388367990 (.node 10301070780 (.leaf 10278686880) (.leaf 10327524480)) (.node 21017842560 (.leaf 10475665200) (.leaf 21084354720))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 9920544480 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 9001312320 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21488544000 (.node 21300519240 (.node 21205285920 (.node 21150866880 (.leaf 21125924820) .empty) (.leaf 21261720480)) (.node 21416915520 (.leaf 21387816450) (.leaf 21475113660))) (.node 21546244720 (.node 21516683760 (.leaf 21501567360) (.leaf 21526464960)) (.node 21827725920 (.leaf 21649708080) (.leaf 21846686400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22475063520 (.node 22115293200 (.node 22037695680 (.node 22015524960 (.leaf 21985964000) .empty) (.leaf 22089427360)) (.node 22348085760 (.leaf 22127545440) (.leaf 22425683280))) (.node 22774872120 (.node 22598785440 (.leaf 22514366160) (.leaf 22771344960)) (.node 22865402560 (.leaf 22813670880) (.leaf 22880183040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21882500640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23279256000 (.node 23087544480 (.node 23013207360 (.node 22988265300 (.leaf 22968865920) .empty) (.leaf 23067626400)) (.node 23162859720 (.leaf 23124060960) (.leaf 23250156930))) (.node 23379024240 (.node 23337454140 (.leaf 23328264960) (.leaf 23350884480)) (.node 23408585200 (.leaf 23388805440) (.leaf 23512048560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 24210426240 (.node 23900036160 (.node 23848304480 (.leaf 23744841120) (.leaf 23877865440)) (.node 23977633680 (.leaf 23951767840) (.leaf 24102983520))) (.node 24443218800 (.node 24337404000 (.leaf 24288023760) (.leaf 24376706640)) (.node 24633685440 (.leaf 24461125920) (.leaf 24676011360))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 23709026880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 22946695200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21106525440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 7195406400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 24949884960 (.node 24850605780 (.node 24809035680 (.node 24779474720 (.leaf 24742523520) .empty) (.leaf 24831206400)) (.node 24929966880 (.leaf 24875547840) (.leaf 24937902990))) (.node 25141596480 (.node 25025200200 (.leaf 24986401440) (.leaf 25112497410)) (.node 25199794620 (.leaf 25190605440) (.leaf 25213224960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 25839974160 (.node 25673693760 (.node 25374389040 (.node 25270925680 (.leaf 25251145920) .empty) (.leaf 25607181600)) (.node 25740205920 (.leaf 25710644960) (.leaf 25762376640))) (.node 26150364240 (.node 25965324000 (.leaf 25903463040) (.leaf 26072766720)) (.node 26305559280 (.leaf 26199744480) (.leaf 26323466400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25241364720 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 26712946260 (.node 26604864000 (.node 26538351840 (.node 26510964480 (.leaf 26496025920) .empty) (.leaf 26590083520)) (.node 26671376160 (.leaf 26641815200) (.leaf 26693546880))) (.node 26812225440 (.node 26792307360 (.leaf 26737888320) (.leaf 26800243470)) (.node 26887540680 (.leaf 26848741920) (.leaf 27003936960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 27602546400 (.node 27275528280 (.node 27159132000 (.node 27103705200 (.leaf 27075565440) .empty) (.leaf 27236729520)) (.node 27536034240 (.leaf 27469522080) (.leaf 27572985440))) (.node 27827664480 (.node 27702314640 (.leaf 27624717120) (.leaf 27765803520)) (.node 28012704720 (.leaf 27935107200) (.leaf 28062084960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 27062135100 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 26391324960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 28533716640 (.node 28400692320 (.node 28358366400 (.node 28253665440 (.leaf 28185806880) .empty) (.leaf 28373304960)) (.node 28467204480 (.leaf 28452424000) (.leaf 28504155680))) (.node 28662583950 (.node 28575286740 (.leaf 28555887360) (.leaf 28579763520)) (.node 28711082400 (.leaf 28674565920) (.leaf 28749881160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 29454384960 (.node 29137868760 (.node 28966045680 (.node 28937905920 (.leaf 28924475580) .empty) (.leaf 29021472480)) (.node 29398374720 (.leaf 29331862560) (.leaf 29435325920))) (.node 29628144000 (.node 29487057600 (.leaf 29464886880) (.leaf 29564655120)) (.node 29797447680 (.leaf 29690004960) (.leaf 29830703760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 28866277440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 30418227840 (.node 30235645440 (.node 30030240240 (.node 29934384480 (.leaf 29924425440) .empty) (.leaf 30220706880)) (.node 30314764480 (.leaf 30263032800) (.leaf 30329544960))) (.node 30612221640 (.node 30442104000 (.leaf 30437627220) (.leaf 30524924430)) (.node 30800246400 (.leaf 30728617920) (.leaf 30828386160))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 31316725440 (.node 31194203040 (.node 31000209240 (.leaf 30883812960) (.leaf 31039008000)) (.node 31260715200 (.leaf 31245934720) (.leaf 31297666400))) (.node 31490484480 (.node 31349398080 (.leaf 31327227360) (.leaf 31426995600)) (.node 31659788160 (.leaf 31552345440) (.leaf 31693044240))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 30845014200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 29875045200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 28167899760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 32212670490 (.node 32097985920 (.node 31892580720 (.node 31796724960 (.leaf 31786765920) .empty) (.leaf 32083047360)) (.node 32177104960 (.leaf 32125373280) (.leaf 32191885440))) (.node 32387264910 (.node 32299967700 (.leaf 32280568320) (.leaf 32304444480)) (.node 32517444960 (.leaf 32474562120) (.leaf 32590958400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 33189567840 (.node 33056543520 (.node 32862549720 (.node 32746153440 (.leaf 32690726640) .empty) (.leaf 32901348480)) (.node 33123055680 (.leaf 33108275200) (.leaf 33160006880))) (.node 33414685920 (.node 33352824960 (.leaf 33211738560) (.leaf 33357804480)) (.node 33555384720 (.leaf 33522128640) (.leaf 33599726160))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 32662586880 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 34166784960 (.node 34054225920 (.node 33987713760 (.node 33754921200 (.leaf 33659065440) .empty) (.leaf 34039445440)) (.node 34142908800 (.leaf 34075010970) (.leaf 34162308180))) (.node 34479164720 (.node 34379785440 (.leaf 34336902600) (.leaf 34453298880)) (.node 34724890200 (.leaf 34608493920) (.leaf 34763688960))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 35384469120 (.node 35051908320 (.node 34985396160 (.leaf 34970615680) (.leaf 35022347360)) (.node 35220144960 (.leaf 35215165440) (.leaf 35277026400))) (.node 35521405920 (.node 35462066640 (.leaf 35417725200) (.leaf 35511446880)) (.node 35617261680 (.leaf 35580504960) (.leaf 35675459820))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 34918884000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 33649106400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 36082846800 (.node 35937351450 (.node 35901785920 (.node 35850054240 (.leaf 35798322560) .empty) (.leaf 35916566400)) (.node 36024648660 (.leaf 36005249280) (.leaf 36029125440))) (.node 36341505200 (.node 36238041840 (.leaf 36199243080) (.leaf 36315639360)) (.node 36484943040 (.leaf 36470834400) (.leaf 36587230680))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 37246809600 (.node 36975218280 (.node 36847736640 (.node 36781224480 (.leaf 36664828200) .empty) (.leaf 36884687840)) (.node 37082485440 (.leaf 37077505920) (.leaf 37139366880))) (.node 37442845440 (.node 37324407120 (.leaf 37280065680) (.leaf 37373787360)) (.node 37533323520 (.leaf 37479602160) (.leaf 37537800300))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 36626029440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 38061583560 (.node 37799691930 (.node 37764126400 (.node 37712394720 (.leaf 37660663040) .empty) (.leaf 37778906880)) (.node 37891465920 (.leaf 37886989140) (.leaf 37945187280))) (.node 38203845680 (.node 38144723760 (.leaf 38100382320) (.leaf 38177979840)) (.node 38449571160 (.leaf 38347283520) (.leaf 38488369920))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 39225546360 (.node 38944825920 (.node 38837558760 (.leaf 38798760000) (.leaf 38939846400)) (.node 39142406160 (.leaf 39109150080) (.leaf 39186747600))) (.node 39487437990 (.node 39395664000 (.leaf 39341942640) (.leaf 39400140780)) (.node 39523003520 (.leaf 39508223040) (.leaf 39574735200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 38643564960 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 37645882560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 35783542080 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 31737385680 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24727743040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 25 4 13501968480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 10475665200 =
      [0, 0, 1396755360, 1396755360, 4888643760, 4888643760, 18390612240, 18390612240, 20020160160, 20020160160, 31194203040, 31194203040, 33522128640, 33522128640, 34918884000, 40738698000, 40738698000, 46791304560, 46791304560, 55637421840, 55637421840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 4 10475665200 = 13501968480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 25 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 25 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 25 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 25 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 25 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 25 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 25 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 25 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 25 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 25 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 25 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 25 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 25 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 25 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 25 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 25 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 25 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 25 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 25 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 25 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 25 4 20 phases = true := by
  decide +kernel

theorem exactSample_25_4 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((13501968480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 25 4 (by decide) 13501968480 10475665200 phases ?_ phasesBound witnessGap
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
