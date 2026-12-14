import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1590749160 (.node 972251280 (.node 698377680 (.node 407386980 (.leaf 336255920) .empty) (.leaf 831402000)) (.node 1193061870 (.leaf 1163962800) (.leaf 1248614640))) (.node 1939938000 (.node 1745944200 (.leaf 1629547920) (.leaf 1784742960)) (.node 1972610640 (.leaf 1962108720) (.leaf 1978736760))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3691424880 (.node 3026303280 (.node 2826766800 (.node 2508986480 (.leaf 2261413440) .empty) (.leaf 2856999600)) (.node 3392120160 (.leaf 3233230000) (.leaf 3409726320))) (.node 4423058640 (.node 4190266080 (.leaf 3957473520) (.leaf 4345461120)) (.node 4681717040 (.leaf 4655851200) (.leaf 4733448720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2095133040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6285399120 (.node 5528823300 (.node 4822131600 (.node 4761666000 (.leaf 4751706960) .empty) (.leaf 5457692240)) (.node 5952838320 (.leaf 5819814000) (.leaf 6130204080))) (.node 6712185480 (.node 6370050960 (.leaf 6314498190) (.leaf 6595789200)) (.node 6906179280 (.leaf 6750984240) (.leaf 7083545040))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8274717360 (.node 7630422800 (.node 7216569360 (.leaf 7100173080) (.leaf 7382849760)) (.node 7978435920 (.leaf 7948203120) (.leaf 8147739600))) (.node 9078909840 (.node 8513556480 (.leaf 8354666320) (.leaf 8531162640)) (.node 9466897440 (.leaf 9311702400) (.leaf 9544494960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7094046960 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4743148410 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10915384480 (.node 9936566640 (.node 9873143280 (.node 9864584730 (.leaf 9854885040) .empty) (.leaf 9883102320)) (.node 10579128560 (.leaf 9943567920) (.leaf 10650259620))) (.node 11406835440 (.node 11074274640 (.leaf 10941250320) (.leaf 11251640400)) (.node 11717225520 (.leaf 11491487280) (.leaf 11833621800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 13069639440 (.node 12310618320 (.node 12204981360 (.leaf 12027615600) (.leaf 12221609400)) (.node 12628996380 (.leaf 12338005680) (.leaf 12751859120))) (.node 13476102640 (.node 13269175920 (.leaf 13099872240) (.leaf 13396153680)) (.node 13652598960 (.leaf 13634992800) (.leaf 13812358560))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11872420560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15065004240 (.node 14924589680 (.node 14588333760 (.node 14433138720 (.leaf 14200346160) .empty) (.leaf 14665931280)) (.node 15004538640 (.leaf 14986021050) (.leaf 15058002960))) (.node 16195710960 (.node 16036820800 (.leaf 15771695940) (.leaf 16062686640)) (.node 16528271760 (.leaf 16373076720) (.leaf 16567070520))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17343045720 (.node 16955058120 (.node 16838661840 (.leaf 16683466800) (.leaf 16877460600)) (.node 17149051920 (.leaf 16993856880) (.leaf 17326417680))) (.node 17900522640 (.node 17459442000 (.leaf 17432054640) (.leaf 17750432700)) (.node 18517590000 (.leaf 18191075760) (.leaf 18597538960))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16612923600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13967553600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9803153360 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 20046026000 (.node 19554575040 (.node 19088989920 (.node 18933794880 (.leaf 18774035280) .empty) (.leaf 19321782480)) (.node 19787367600 (.leaf 19709770080) (.leaf 19887135840))) (.node 20893132260 (.node 20125974960 (.leaf 20107457370) (.leaf 20186440560)) (.node 21184122960 (.leaf 21158257120) (.leaf 21211510320))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22076494440 (.node 21734359920 (.node 21649708080 (.node 21494513040 (.leaf 21317147280) .empty) (.leaf 21688506840)) (.node 21960098160 (.leaf 21804903120) (.leaf 22030641360))) (.node 22464482040 (.node 22270488240 (.leaf 22115293200) (.leaf 22447854000)) (.node 22580878320 (.leaf 22553490960) (.leaf 22871869020))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 21300519240 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24443218800 (.node 23877865440 (.node 23657543910 (.node 23639026320 (.leaf 23578560720) .empty) (.leaf 23718975280)) (.node 24055231200 (.leaf 23977633680) (.leaf 24210426240))) (.node 49274425200 (.node 49246207920 (.leaf 49185742320) (.leaf 49256166960)) (.node 49542489360 (.leaf 49352022720) (.leaf 49584815280))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 50981570640 (.node 50316449040 (.node 49817607840 (.leaf 49756346640) (.leaf 50050400400)) (.node 50615753760 (.leaf 50457787380) (.leaf 50774643920))) (.node 51746460480 (.node 51181107120 (.leaf 51150874320) (.leaf 51447155760)) (.node 52029137160 (.leaf 51912740880) (.leaf 52067935920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 49662412800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23021958960 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 53600486940 (.node 52814812050 (.node 52417124760 (.node 52378326000 (.leaf 52311813840) .empty) (.leaf 52759259280)) (.node 53035622640 (.leaf 52947374480) (.leaf 53176471920))) (.node 54367644240 (.node 54007873920 (.leaf 53671618000) (.leaf 54307178640)) (.node 54395861520 (.leaf 54377603280) (.leaf 54473459040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 55579223700 (.node 54939044160 (.node 54783849120 (.leaf 54706251600) (.leaf 54877782960)) (.node 55171836720 (.leaf 55120105040) (.leaf 55437885360))) (.node 56302543440 (.node 56103006960 (.leaf 55896080240) (.leaf 56272310640)) (.node 56815078320 (.leaf 56568592080) (.leaf 56867896800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 54663925680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 57936248370 (.node 57499762320 (.node 57344567280 (.node 57189372240 (.leaf 57150573480) .empty) (.leaf 57433250160)) (.node 57720302640 (.leaf 57538561080) (.leaf 57880695600))) (.node 58721923260 (.node 58157058960 (.leaf 58068810800) (.leaf 58297908240)) (.node 58896517680 (.leaf 58793054320) (.leaf 59129310240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 60241541360 (.node 59785362000 (.node 59517297840 (.leaf 59428614960) (.leaf 59594895360)) (.node 59905285440 (.leaf 59827687920) (.leaf 60060480480))) (.node 61017516560 (.node 60559321680 (.leaf 60293273040) (.leaf 60700660020)) (.node 61353772480 (.leaf 61224443280) (.leaf 61393746960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 59362102800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 57034177200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 52223130960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18756429120 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 62554686480 (.node 62155613520 (.node 61936514640 (.node 61690028400 (.leaf 61486334910) .empty) (.leaf 61989333120)) (.node 62310808560 (.leaf 62272009800) (.leaf 62466003600))) (.node 63057684690 (.node 62841738960 (.leaf 62621198640) (.leaf 63002131920)) (.node 63190247120 (.leaf 63120039840) (.leaf 63278495280))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 64716331680 (.node 64250746560 (.node 63914490640 (.node 63843359580 (.leaf 63419344560) .empty) (.leaf 64017954000)) (.node 64550051280 (.leaf 64483539120) (.leaf 64638734160))) (.node 65181916800 (.node 64949124240 (.leaf 64906798320) (.leaf 65026721760)) (.node 65414709360 (.leaf 65362977680) (.leaf 65680758000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 63298413360 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 67057950960 (.node 66515183280 (.node 66345879600 (.node 65822096340 (.leaf 65715970320) .empty) (.leaf 66475208800)) (.node 66811464720 (.leaf 66607771230) (.leaf 67005458520))) (.node 67393446120 (.node 67121854800 (.leaf 67110769440) (.leaf 67277049840)) (.node 67587439920 (.leaf 67432244880) (.leaf 67676122800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 69372182880 (.node 68540780880 (.node 68241476160 (.leaf 68123568240) (.leaf 68419849680)) (.node 69035926960 (.leaf 68964795900) (.leaf 69139390320))) (.node 69837768000 (.node 69671487600 (.leaf 69604975440) (.leaf 69760170480)) (.node 70070560560 (.leaf 70028234640) (.leaf 70148158080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 67742634960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 65684258640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 71729207550 (.node 70943532660 (.node 70805694960 (.node 70802194320 (.leaf 70536145680) .empty) (.leaf 70837406640)) (.node 71596645120 (.leaf 71467315920) (.leaf 71636619600))) (.node 72232205760 (.node 72126894840 (.leaf 71932901040) (.leaf 72179387280)) (.node 72398486160 (.leaf 72243291120) (.leaf 72514882440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 74086232220 (.node 73362912480 (.node 72797559120 (.leaf 72708876240) (.leaf 72864071280)) (.node 73648214640 (.leaf 73541286000) (.leaf 73928265840))) (.node 74616862320 (.node 74260826640 (.leaf 74157363280) (.leaf 74493619200)) (.node 74792923920 (.leaf 74726411760) (.leaf 74881606800))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 72553681200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 76758055920 (.node 75657582000 (.node 75269594400 (.node 75191996880 (.leaf 75149670960) .empty) (.leaf 75605850320)) (.node 75958842960 (.leaf 75923630640) (.leaf 76064968980))) (.node 77248331160 (.node 77054337360 (.leaf 76850643870) (.leaf 77209532400)) (.node 77403526200 (.leaf 77364727440) (.leaf 77519922480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 79049702160 (.node 78166568480 (.node 77918995440 (.leaf 77830312560) (.leaf 77985507600)) (.node 78662722320 (.leaf 78484348800) (.leaf 78769650960))) (.node 79738298640 (.node 79382262960 (.leaf 79278799600) (.leaf 79615055520)) (.node 79914360240 (.leaf 79847848080) (.leaf 80003043120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77636318760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 74959204320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 70484414000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 81186405300 (.node 80727286640 (.node 80391030720 (.node 80313433200 (.leaf 80271107280) .empty) (.leaf 80400730410)) (.node 81045066960 (.leaf 80779018320) (.leaf 81080279280))) (.node 82175773680 (.node 81879492240 (.leaf 81612170640) (.leaf 81972080190)) (.node 82369767480 (.leaf 82330968720) (.leaf 82486163760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 83784158640 (.node 83106943920 (.node 82951748880 (.leaf 82757755080) (.leaf 83040431760)) (.node 83517754320 (.leaf 83288004800) (.leaf 83605785120))) (.node 84736491840 (.node 84400235920 (.leaf 84171138480) (.leaf 84503699280)) (.node 84969284400 (.leaf 84859734960) (.leaf 85035796560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 82641358800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 86572966480 (.node 85848722960 (.node 85512467040 (.node 85392543600 (.leaf 85202076960) .empty) (.leaf 85522166730)) (.node 86166503280 (.leaf 85900454640) (.leaf 86307841620))) (.node 87491203800 (.node 87297210000 (.leaf 86733606960) (.leaf 87452405040)) (.node 87762795120 (.leaf 87607600080) (.leaf 87879191400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89292574800 (.node 88639190640 (.node 88409441120 (.leaf 88286578380) (.leaf 88427916720)) (.node 88745697040 (.leaf 88727221440) (.leaf 88905594960))) (.node 89625135600 (.node 89521672240 (.leaf 89469940560) (.leaf 89576126640)) (.node 89981171280 (.leaf 89857928160) (.leaf 90090720720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 88073185200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 85124479440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91429277940 (.node 90810261360 (.node 90513979920 (.node 90323513280 (.leaf 90245915760) .empty) (.leaf 90643603050)) (.node 91021890960 (.leaf 90970159280) (.leaf 91287939600))) (.node 92418646320 (.node 91953061200 (.leaf 91694402800) (.leaf 92224652520)) (.node 92573841360 (.leaf 92535042600) (.leaf 92612640120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 93848657760 (.node 93408014700 (.node 93000627720 (.leaf 92884231440) (.leaf 93194621520)) (.node 93760626960 (.leaf 93549353040) (.leaf 93815401680))) (.node 94591376880 (.node 94027031280 (.leaf 93867133360) (.leaf 94414011120)) (.node 94697562960 (.leaf 94643108560) (.leaf 94746571920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 92729036400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 96143327280 (.node 95635416240 (.node 95444949600 (.node 95367352080 (.leaf 95212157040) .empty) (.leaf 95544717840)) (.node 95931697680 (.leaf 95765039370) (.leaf 96091595600))) (.node 96958101240 (.node 96550714260 (.leaf 96409375920) (.leaf 96815839120)) (.node 97346088840 (.leaf 97074497520) (.leaf 97384887600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 98936838000 (.node 98122064040 (.node 97734076440 (.leaf 97695277680) (.leaf 98005667760)) (.node 98670789360 (.leaf 98529451020) (.leaf 98882063280))) (.node 99535447440 (.node 99148467600 (.leaf 98988569680) (.leaf 99315125910)) (.node 99868008240 (.leaf 99712813200) (.leaf 100100800800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 97540082640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 94979364480 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90157232880 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 80080640640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 61423979760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 11 29952642720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 70148158080 =
      [0, 0, 775975200, 12493200720, 17149051920, 26072766720, 29176667520, 31504593120, 34530896400, 36082846800, 37867589760, 39186747600, 69139390320, 69139390320, 78606287760, 92185853760, 101652751200, 129044675760, 132381369120, 140063523600, 145107362400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 11 70148158080 = 29952642720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 11 20 phases = true := by
  decide +kernel

theorem exactSample_65_11 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29952642720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 11 (by decide) 29952642720 70148158080 phases ?_ phasesBound witnessGap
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
