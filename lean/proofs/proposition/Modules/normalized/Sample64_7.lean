import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1396755360 (.node 465585120 (.node 199536480 (.node 161164080 (.leaf 99768240) .empty) (.leaf 404323920)) (.node 775975200 (.leaf 517316800) (.leaf 835314480))) (.node 1862340480 (.node 1829084400 (.leaf 1736990640) (.leaf 1844433360)) (.node 2017535520 (.leaf 1888206320) (.leaf 2095133040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3420259920 (.node 2593974240 (.node 2405523120 (.node 2327925600 (.leaf 2250328080) .empty) (.leaf 2560718160)) (.node 3153281040 (.leaf 2645370000) (.leaf 3358864080))) (.node 4035071040 (.node 3724680960 (.leaf 3458632320) (.leaf 3776412640)) (.node 4655851200 (.leaf 4094410320) (.leaf 4986661680))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2146864720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5819814000 (.node 5509423920 (.node 5354228880 (.node 5276631360 (.leaf 5103529200) .empty) (.leaf 5405960560)) (.node 5587021440 (.leaf 5535289760) (.leaf 5664618960))) (.node 6412376880 (.node 5904465840 (.leaf 5853070080) (.leaf 6340173840)) (.node 6679355760 (.leaf 6617959920) (.leaf 6717728160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8362625040 (.node 7449361920 (.node 7294166880 (.leaf 6983776800) (.leaf 7353506160)) (.node 8245757520 (.leaf 7914947040) (.leaf 8347276080))) (.node 8768519760 (.node 8613324720 (.leaf 8535727200) (.leaf 8665056400)) (.node 8846117280 (.leaf 8794385600) (.leaf 8923714800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6920287920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 5088180240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10179383760 (.node 9877055760 (.node 9599269680 (.node 9163561680 (.leaf 9112165920) .empty) (.leaf 9671472720)) (.node 9976824000 (.leaf 9938451600) (.leaf 10076592240))) (.node 10841482080 (.node 10553262720 (.leaf 10242872640) (.leaf 10708457760)) (.node 11606371920 (.leaf 11174042880) (.leaf 11621720880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12828095280 (.node 12105213120 (.node 12027615600 (.node 11924152240 (.leaf 11872420560) .empty) (.leaf 12053481440)) (.node 12338005680 (.leaf 12182810640) (.leaf 12570798240))) (.node 13235919840 (.node 12930568560 (.leaf 12858365520) (.leaf 13197547440)) (.node 13335688080 (.leaf 13304990160) (.leaf 13438479600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11794823040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15131516400 (.node 14865467760 (.node 14100577920 (.node 13967553600 (.leaf 13812358560) .empty) (.leaf 14433138720)) (.node 15053918880 (.leaf 14880816720) (.leaf 15104129040))) (.node 15441906480 (.node 15286711440 (.leaf 15183248080) (.leaf 15364308960)) (.node 15700564880 (.leaf 15597101520) (.leaf 15829894080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16761064320 (.node 16495015680 (.node 16189664400 (.leaf 16117461360) (.leaf 16450674240)) (.node 16594783920 (.leaf 16564086000) (.leaf 16697575440))) (.node 17692234560 (.node 17226649440 (.leaf 17071454400) (.leaf 17359673760)) (.node 18139912560 (.leaf 18124563600) (.leaf 18363224880))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16087191120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13501968480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9078909840 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19709770080 (.node 18959660720 (.node 18701002320 (.node 18623404800 (.leaf 18442343920) .empty) (.leaf 18856197360)) (.node 19448760240 (.leaf 19088989920) (.leaf 19554575040))) (.node 19956671280 (.node 19823181840 (.leaf 19754111520) (.leaf 19853879760)) (.node 20330550240 (.leaf 20020160160) (.leaf 20464582320))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21882500640 (.node 21399008400 (.node 20951330400 (.node 20669528880 (.leaf 20618769600) .empty) (.leaf 21383659440)) (.node 21622320720 (.leaf 21483427680) (.leaf 21649708080))) (.node 22218756560 (.node 22089427360 (.leaf 21960098160) (.leaf 22115293200)) (.node 22707856080 (.leaf 22348085760) (.leaf 22968865920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20485745280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23928624720 (.node 23723678160 (.node 23279256000 (.node 23215767120 (.leaf 23112975600) .empty) (.leaf 23589646080)) (.node 23868084240 (.leaf 23744841120) (.leaf 23877865440))) (.node 24742523520 (.node 24642755280 (.leaf 24210426240) (.leaf 24658104240)) (.node 24881416560 (.leaf 24765546960) (.leaf 25141596480))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26372071440 (.node 25607181600 (.node 25374389040 (.leaf 25348523200) (.leaf 25477852400)) (.node 26227961760 (.leaf 26072766720) (.leaf 26341373520))) (.node 26982774000 (.node 26538351840 (.leaf 26474862960) (.leaf 26848741920)) (.node 27127180080 (.leaf 27003936960) (.leaf 27136961280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25219194000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23082277680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28736948240 (.node 28478289840 (.node 28024642800 (.node 28001619360 (.leaf 27901851120) .empty) (.leaf 28400692320)) (.node 28607619040 (.leaf 28510962480) (.leaf 28633484880))) (.node 29487057600 (.node 28866277440 (.leaf 28788679920) (.leaf 29331862560)) (.node 29631167280 (.leaf 29600469360) (.leaf 29733958800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31160946960 (.node 30366496160 (.node 30241869840 (.leaf 30107837760) (.leaf 30263032800)) (.node 30396057120 (.leaf 30386275920) (.leaf 30728617920))) (.node 31737385680 (.node 31283738640 (.leaf 31260715200) (.leaf 31360483440)) (.node 31892580720 (.leaf 31770058320) (.leaf 31996044080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29797447680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32993054640 (.node 32632039440 (.node 32358165840 (.node 32254702480 (.leaf 32125373280) .empty) (.leaf 32590958400)) (.node 32859565200 (.leaf 32746153440) (.leaf 32890263120))) (.node 33522128640 (.node 33366933600 (.leaf 33056543520) (.leaf 33500965680)) (.node 33645371760 (.leaf 33625592000) (.leaf 34008876720))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35384469120 (.node 34996481520 (.node 34542834480 (.leaf 34519811040) (.leaf 34619579280)) (.node 35255139920 (.leaf 35151676560) (.leaf 35306871600))) (.node 35891135280 (.node 35617261680 (.leaf 35513798320) (.leaf 35850054240)) (.node 36118661040 (.leaf 36005249280) (.leaf 36149358960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34453298880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32047775760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27469522080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18390612240 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 37778906880 (.node 36760061520 (.node 36352396080 (.node 36315639360 (.leaf 36252150480) .empty) (.leaf 36626029440)) (.node 36884687840 (.leaf 36781224480) (.leaf 37267972560))) (.node 38410772400 (.node 37878675120 (.leaf 37801930320) (.leaf 38255577360)) (.node 38565967440 (.leaf 38514235760) (.leaf 38643564960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 39574735200 (.node 39150231120 (.node 39031552560 (.node 38876357520 (.leaf 38772894160) .empty) (.leaf 39109150080)) (.node 39408454800 (.leaf 39264345120) (.leaf 39485199600))) (.node 40040320320 (.node 39885125280 (.leaf 39611491920) (.leaf 40019157360)) (.node 40527068400 (.leaf 40505905440) (.leaf 40971490560))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 38721162480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 41902660800 (.node 41514673200 (.node 41281880640 (.node 41137770960 (.leaf 41061026160) .empty) (.leaf 41395994640)) (.node 41773331600 (.leaf 41669868240) (.leaf 41825063280))) (.node 84658894320 (.node 84419047440 (.leaf 83911136400) (.leaf 84470443200)) (.node 84814089360 (.leaf 84736491840) (.leaf 84917552720))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 85434869520 (.node 85215770640 (.node 85176211120 (.leaf 85046881920) (.leaf 85202076960)) (.node 85327426800 (.leaf 85235333040) (.leaf 85335101280))) (.node 86547100640 (.node 86229102960 (.leaf 85667662080) (.leaf 86288442240)) (.node 86660093520 (.leaf 86598832320) (.leaf 86903253360))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 84969284400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41038002720 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 88228380240 (.node 87917990160 (.node 87678143280 (.node 87170232240 (.leaf 87064417440) .empty) (.leaf 87729539040)) (.node 88176648560 (.leaf 87995587680) (.leaf 88186054320))) (.node 88461172800 (.node 88383575280 (.leaf 88305977760) (.leaf 88435306960)) (.node 88494428880 (.leaf 88474866480) (.leaf 88586522640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 90937239120 (.node 90162349200 (.node 89547538080 (.node 88926757920 (.leaf 88693965360) .empty) (.leaf 89857928160)) (.node 90323513280 (.leaf 90223745040) (.leaf 90429328080))) (.node 91242431280 (.node 90988634880 (.leaf 90944293440) (.leaf 91177086000)) (.node 91435744400 (.leaf 91254683520) (.leaf 91445150160))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 88594197120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 91953061200 (.node 91733962320 (.node 91694402800 (.node 91642671120 (.leaf 91565073600) .empty) (.leaf 91720268640)) (.node 91845618480 (.leaf 91753524720) (.leaf 91853292960))) (.node 93482840880 (.node 93117024000 (.leaf 92185853760) (.leaf 93421445040)) (.node 93582609120 (.leaf 93528887760) (.leaf 93979725840))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 94704246000 (.node 94436181840 (.node 94203389280 (.leaf 94196334960) (.leaf 94247730720)) (.node 94513779360 (.leaf 94501527120) (.leaf 94694840240))) (.node 94953498640 (.node 94824169440 (.leaf 94746571920) (.leaf 94901766960)) (.node 94993058160 (.leaf 94979364480) (.leaf 95012620560))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 94048194240 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 91487476080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 86964649200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 96841704960 (.node 96376119840 (.node 95444949600 (.node 95212157040 (.leaf 95112388800) .empty) (.leaf 95977046880)) (.node 96741936720 (.leaf 96583046560) (.leaf 96787983600))) (.node 97772875200 (.node 97455430800 (.leaf 97238821680) (.leaf 97462485120)) (.node 97963341840 (.leaf 97953936080) (.leaf 98005667760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 99083864880 (.node 98363810160 (.node 98238460320 (.node 98212594480 (.leaf 98160862800) .empty) (.leaf 98316057840)) (.node 98471252880 (.leaf 98371484640) (.leaf 98704045440))) (.node 100001032560 (.node 99635215680 (.leaf 99236142720) (.leaf 99842142400)) (.node 100100800800 (.leaf 100047079440) (.leaf 100497917520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 98083265280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 101471690320 (.node 101222437680 (.node 101031971040 (.node 100721580960 (.leaf 100714526640) .empty) (.leaf 101213031920)) (.node 101342361120 (.leaf 101264763600) (.leaf 101419958640))) (.node 101630580480 (.node 101575153680 (.leaf 101497556160) (.leaf 101622906000)) (.node 101963141280 (.leaf 101730348720) (.leaf 102342960720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 103825481760 (.node 103260128400 (.node 102894311520 (.leaf 102743681040) (.leaf 103101238240)) (.node 103359896640 (.leaf 103306175280) (.leaf 103757013360))) (.node 104481533520 (.node 103980676800 (.leaf 103973622480) (.leaf 104291066880)) (.node 104601456960 (.leaf 104523859440) (.leaf 104679054480))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 102495238560 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 100566385920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 106002776880 (.node 104889676320 (.node 104860115360 (.node 104834249520 (.leaf 104756652000) .empty) (.leaf 104882001840)) (.node 105222237120 (.leaf 104989444560) (.leaf 105754334400))) (.node 106925298480 (.node 106565271120 (.leaf 106519224240) (.leaf 106618992480)) (.node 107239772640 (.leaf 107084577600) (.leaf 107550162720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 108946918080 (.node 108015747840 (.node 107860552800 (.leaf 107782955280) (.leaf 107989882000)) (.node 108119211200 (.leaf 108093345360) (.leaf 108248540400))) (.node 109824366960 (.node 109261872720 (.leaf 109013430240) (.leaf 109778320080)) (.node 110184394320 (.leaf 109878088320) (.leaf 110343673440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 107740629360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 111507636240 (.node 111248977840 (.node 111042051120 (.node 110999725200 (.leaf 110809258560) .empty) (.leaf 111119648640)) (.node 111352441200 (.leaf 111274843680) (.leaf 111378307040))) (.node 113083462800 (.node 112520968560 (.leaf 112272526080) (.leaf 113037415920)) (.node 113602769280 (.leaf 113137184160) (.leaf 113757964320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 115025390480 (.node 114533939520 (.node 114378744480 (.leaf 114258821040) (.leaf 114508073680)) (.node 114766732080 (.leaf 114611537040) (.leaf 114999524640))) (.node 115775499840 (.node 115465109760 (.leaf 115274643120) (.leaf 115531621920)) (.node 116342558640 (.leaf 116296511760) (.leaf 116396280000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 114068354400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 110498868480 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 104730786160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 95104714320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 36226103760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 7 33754921200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 41902660800 =
      [0, 0, 7449361920, 7449361920, 8613324720, 8613324720, 13967553600, 47722474800, 47722474800, 58663725120, 58663725120, 73795241520, 73795241520, 86831624880, 86831624880, 104291066880, 104291066880, 105455029680, 105455029680, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 7 41902660800 = 33754921200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 7 20 phases = true := by
  decide +kernel

theorem exactSample_64_7 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((33754921200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 7 (by decide) 33754921200 41902660800 phases ?_ phasesBound witnessGap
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
