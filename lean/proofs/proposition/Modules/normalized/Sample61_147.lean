import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 299304720 (.node 174594420 (.node 89535600 (.leaf 36756720) .empty) (.leaf 199536480)) (.node 402096240 (.leaf 349188840) (.leaf 853572720))) (.node 1836474640 (.node 1542250710 (.node 1430011440 (.leaf 1355674320) .empty) (.leaf 1629547920)) (.node 2043401360 (.leaf 1939938000) (.leaf 2250328080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3026303280 (.node 2860022880 (.node 2735312580 (.node 2560718160 (.leaf 2327925600) .empty) (.leaf 2760254640)) (.node 2971528560 (.leaf 2909907000) (.leaf 2990489040))) (.node 3890961360 (.node 3530687160 (.leaf 3068629200) (.leaf 3724680960)) (.node 4102968870 (.leaf 4090497840) (.leaf 4296080880))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2310018480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5320972800 (.node 5121436320 (.node 4530501360 (.node 4500656160 (.leaf 4423058640) .empty) (.leaf 4888643760)) (.node 5210971920 (.leaf 5199033840) (.leaf 5296030740))) (.node 6091405320 (.node 5523532560 (.leaf 5470625160) (.leaf 5975009040)) (.node 6334408080 (.leaf 6285399120) (.leaf 6477110640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 7164837680 (.node 6962613840 (.node 6957910960 (.leaf 6750984240) .empty) (.leaf 7061374320)) (.node 7371764400 (.leaf 7268301040) (.leaf 7431454800))) (.node 7781922720 (.node 7578691120 (.leaf 7510623120) (.leaf 7682154480)) (.node 7881690960 (.leaf 7856748900) (.leaf 8031343320))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6551447760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4306662360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9544494960 (.node 8846117280 (.node 8190065520 (.node 8147739600 (.leaf 8111925360) .empty) (.leaf 8652123480)) (.node 9211934160 (.leaf 9012397680) (.leaf 9417517200))) (.node 10242872640 (.node 9829019200 (.node 9708819120 (.leaf 9622092480) .empty) (.leaf 10010080080)) (.node 10332408240 (.leaf 10320470160) (.leaf 10342640880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11672884080 (.node 11212841640 (.node 10856598480 (.node 10592061480 (.leaf 10442409120) .empty) (.leaf 11012878800)) (.node 11406835440 (.leaf 11324673360) (.leaf 11610528930))) (.node 12182810640 (.node 12079347280 (.leaf 11872420560) (.leaf 12084050160)) (.node 12389737360 (.leaf 12286274000) (.leaf 12493200720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10417467060 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13808274480 (.node 13233361680 (.node 12978185220 (.node 12903359040 (.leaf 12803590800) .empty) (.leaf 13003127280)) (.node 13311501840 (.leaf 13269175920) (.leaf 13773559800))) (.node 14171247090 (.node 13967553600 (.leaf 13913832240) (.leaf 14133834000)) (.node 14538953520 (.leaf 14333370480) (.leaf 14665931280))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15978034800 (.node 15441906480 (.node 15157382240 (.node 14984489520 (.leaf 14830255440) .empty) (.leaf 15364308960)) (.node 15464077200 (.leaf 15453844560) (.leaf 15538903380))) (.node 16446109680 (.node 16134315120 (.leaf 16062686640) (.leaf 16334277960)) (.node 16594783920 (.leaf 16528271760) (.leaf 16731965250))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14743528800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12700127440 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8092964880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18024795360 (.node 17614637040 (.node 17304246960 (.node 17205486480 (.leaf 16838661840) .empty) (.leaf 17407710320)) (.node 17821563760 (.leaf 17718100400) (.leaf 17925027120))) (.node 18354798000 (.node 18099621540 (.node 18061963920 (.leaf 18028490480) .empty) (.leaf 18235417200)) (.node 18432938160 (.leaf 18390612240) (.leaf 18507008520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20278818560 (.node 19677818160 (.node 19255270320 (.node 19088989920 (.leaf 19035268560) .empty) (.leaf 19292683410)) (.node 19864965120 (.leaf 19787367600) (.leaf 19872019440))) (.node 21099471120 (.node 20585513520 (.leaf 20485745280) (.leaf 20660339700)) (.node 21255751440 (.leaf 21184122960) (.leaf 21282140880))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18894996120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22736073360 (.node 21936222000 (.node 21853401570 (.node 21716220240 (.leaf 21649708080) .empty) (.leaf 21915756720)) (.node 22326922800 (.leaf 21960098160) (.leaf 22458355920))) (.node 23149926800 (.node 23046463440 (.leaf 22943000080) (.leaf 23146231680)) (.node 23221057860 (.leaf 23183400240) (.leaf 23356853520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24837175440 (.node 24177170160 (.node 24132828720 (.node 24016432440 (.leaf 23766004080) .empty) (.leaf 24156704880)) (.node 24376706640 (.leaf 24210426240) (.leaf 24799254480))) (.node 51447155760 (.node 24993455760 (.leaf 24908803920) (.leaf 25607181600)) (.node 51805298160 (.leaf 51474543120) (.leaf 51835143360))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23512048560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21455714280 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 53309496240 (.node 52533521040 (.node 52245301680 (.node 52232830650 (.leaf 52039718640) .empty) (.leaf 52353821520)) (.node 53090397360 (.leaf 52611118560) (.leaf 53267170320))) (.node 53600486940 (.node 53475776640 (.leaf 53425892520) (.leaf 53575544880)) (.node 54025781040 (.leaf 54007873920) (.leaf 54085471440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 55404629280 (.node 54793548810 (.node 54602788240 (.node 54499324880 (.leaf 54395861520) .empty) (.leaf 54706251600)) (.node 54913178320 (.leaf 54905788080) (.leaf 55016641680))) (.node 56036494800 (.node 55933703280 (.leaf 55482226800) (.leaf 55986610680)) (.node 56161205100 (.leaf 56103006960) (.leaf 56568592080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 54292398160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 57607205040 (.node 57167201520 (.node 57161154960 (.node 56956579680 (.leaf 56926734480) .empty) (.leaf 57163506400)) (.node 57366738000 (.leaf 57354266970) (.leaf 57577359840))) (.node 58430932560 (.node 57965347440 (.leaf 57654957360) (.leaf 58211833680)) (.node 58547328840 (.leaf 58497444720) (.leaf 58597212960))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 59724224560 (.node 59206907760 (.node 59129310240 (.node 58721923260 (.leaf 58651472880) .empty) (.leaf 59147217360)) (.node 59517297840 (.leaf 59413834480) (.leaf 59620761200))) (.node 60526065600 (.node 60034614640 (.leaf 59827687920) (.leaf 60138078000)) (.node 61058162880 (.leaf 61055139600) (.leaf 61108047000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 58600236240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 56595979440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 51912740880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16794320400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 62491869440 (.node 62048170800 (.node 61690028400 (.node 61443542160 (.leaf 61224443280) .empty) (.leaf 62000418480)) (.node 62288637840 (.leaf 62078016000) (.leaf 62488174320))) (.node 63086783760 (.node 62728641360 (.node 62698796160 (.leaf 62494220880) .empty) (.leaf 62776393680)) (.node 63552368880 (.leaf 63494170740) (.leaf 63618881040))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 64949124240 (.node 64638734160 (.node 64173149040 (.node 63721672560 (.leaf 63718649280) .empty) (.leaf 64250746560)) (.node 64749587760 (.leaf 64742197520) (.leaf 64861827030))) (.node 65362977680 (.node 65156050960 (.leaf 65052587600) (.leaf 65259514320)) (.node 65629594800 (.leaf 65569904400) (.leaf 65647501920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 63668765160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 67199452320 (.node 66345879600 (.node 66179599200 (.node 66176575920 (.leaf 66125339280) .empty) (.leaf 66229483320)) (.node 66811464720 (.leaf 66564978480) (.leaf 67121854800))) (.node 67609610640 (.node 67410074160 (.leaf 67301554320) (.leaf 67422545190)) (.node 67615657200 (.leaf 67613305760) (.leaf 67820232480))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 69294585360 (.node 68640549120 (.node 68530548240 (.node 68208220080 (.leaf 68180832720) .empty) (.leaf 68615607060)) (.node 68790201480 (.leaf 68740317360) (.leaf 68843108880))) (.node 69983263350 (.node 69796686960 (.leaf 69604975440) (.leaf 69871024080)) (.node 70277487280 (.leaf 70070560560) (.leaf 70380950640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 67850077680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 66054888900 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 71509641840 (.node 71201267280 (.node 70768938240 (.node 70751031120 (.leaf 70691340720) .empty) (.leaf 71176325220)) (.node 71350919640 (.leaf 71301035520) (.leaf 71467315920))) (.node 72737093520 (.node 72531510480 (.node 72243291120 (.leaf 72165693600) .empty) (.leaf 72543981510)) (.node 72941668800 (.leaf 72864071280) (.leaf 72971514000))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 73911637800 (.node 73651984560 (.node 73599205680 (.node 73562448960 (.leaf 73329656400) .empty) (.leaf 73640046480)) (.node 73761985440 (.leaf 73737043380) (.leaf 73861753680))) (.node 74726411760 (.node 74416021680 (.leaf 73964545200) (.leaf 74532417960)) (.node 74918123280 (.leaf 74775420720) (.leaf 74992460400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 73302269040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 75890374560 (.node 75502386960 (.node 75398923600 (.node 75308393160 (.leaf 75191996880) .empty) (.leaf 75403626480)) (.node 75812777040 (.leaf 75605850320) (.leaf 75872467440))) (.node 76472355960 (.node 76297761540 (.leaf 76123167120) (.leaf 76322703600)) (.node 76552938000 (.leaf 76533977520) (.leaf 76588752240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78270031840 (.node 77858529840 (.node 77453410320 (.node 77287129920 (.leaf 77093136120) .empty) (.leaf 77652946800)) (.node 78063105120 (.leaf 77985507600) (.leaf 78149831760))) (.node 78773420880 (.node 78683885280 (.leaf 78451092720) (.leaf 78761482800)) (.node 78858479700 (.leaf 78783653520) (.leaf 78883421760))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 76631078160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 75104699670 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 70484414000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80623823280 (.node 80113896720 (.node 79653854280 (.node 79453891440 (.leaf 79085981520) .empty) (.leaf 79847848080)) (.node 80520359920 (.leaf 80313433200) (.leaf 80525062800))) (.node 81011810880 (.node 80934213360 (.node 80830750000 (.leaf 80727286640) .empty) (.leaf 80993903760)) (.node 81141140080 (.leaf 81073072080) (.leaf 81244603440))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 82249287120 (.node 81674374320 (.node 81593792280 (.node 81444139920 (.leaf 81419197860) .empty) (.leaf 81655413840)) (.node 81752514480 (.leaf 81710188560) (.leaf 82214572440))) (.node 82774383120 (.node 82574846640 (.leaf 82408566240) (.leaf 82612259730)) (.node 83106943920 (.leaf 82979966160) (.leaf 83184541440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 81344371680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84503699280 (.node 83905089840 (.node 83882919120 (.node 83805321600 (.leaf 83391468160) .empty) (.leaf 83894857200)) (.node 84004858080 (.leaf 83979916020) (.leaf 84419047440))) (.node 84969284400 (.node 84775290600 (.leaf 84575327760) (.leaf 84887122320)) (.node 85172977890 (.leaf 85035796560) (.leaf 85235333040))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 86469503120 (.node 86159113040 (.node 85848722960 (.node 85745259600 (.leaf 85646499120) .empty) (.leaf 86055649680)) (.node 86366039760 (.leaf 86262576400) (.leaf 86465808000))) (.node 86795810640 (.node 86540634180 (.leaf 86502976560) (.leaf 86676429840)) (.node 86873950800 (.leaf 86831624880) (.leaf 87336008760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 85434869520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 83271268080 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 88719831200 (.node 88228380240 (.node 87733696050 (.node 87696282960 (.leaf 87530002560) .empty) (.leaf 87895819440)) (.node 88313032080 (.leaf 88305977760) (.leaf 88546938480))) (.node 89508739320 (.node 89026526160 (.leaf 88926757920) (.leaf 89101352340)) (.node 89625135600 (.leaf 89540483760) (.leaf 89696764080))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 90767935440 (.node 90294414210 (.node 90090720720 (.node 90008558640 (.leaf 89896726920) .empty) (.leaf 90157232880)) (.node 90377234640 (.leaf 90356769360) (.leaf 90401110800))) (.node 91280549360 (.node 90970159280 (.leaf 90866695920) (.leaf 91177086000)) (.node 91487476080 (.leaf 91384012720) (.leaf 91587244320))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 89723153520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 92597717520 (.node 91953061200 (.node 91797866160 (.node 91662070500 (.leaf 91624412880) .empty) (.leaf 91917246960)) (.node 92457445080 (.leaf 91995387120) (.leaf 92573841360))) (.node 93240267120 (.node 92817719280 (.leaf 92651438880) (.leaf 92855132370)) (.node 93434468400 (.leaf 93349816560) (.leaf 94048194240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 95478205680 (.node 94856121360 (.node 94746571920 (.node 94661920080 (.leaf 94222788660) .empty) (.leaf 94818200400)) (.node 95212157040 (.leaf 95018163240) (.leaf 95278669200))) (.node 96020804880 (.node 95522547120 (.leaf 95498670960) (.leaf 95889371760)) (.node 96505449040 (.leaf 96298522320) (.leaf 96608912400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 94147962480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 91590939440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 87476281200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79033074120 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 61157931120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 147 33987713760) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (147 * (maximumGapScale / 10) : ℕ) 90090720720 =
      [0, 3724680960, 17692234560, 22348085760, 37246809600, 71234523360, 71234523360, 73562448960, 79149470400, 81011810880, 86133247200, 97307290080, 106618992480, 108946918080, 109412503200, 114068354400, 122448886560, 125707982400, 130363833600, 131760588960, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 147 90090720720 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 147 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 147 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 147 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 147 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 147 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 147 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 147 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 147 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 147 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 147 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 147 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 147 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 147 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 147 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 147 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 147 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 147 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 147 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 147 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 147 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 147 20 phases = true := by
  decide +kernel

theorem exactSample_61_147 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((147 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 147 (by decide) 33987713760 90090720720 phases ?_ phasesBound witnessGap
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
