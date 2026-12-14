import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 232792560 (.node 155195040 (.node 116396280 (.leaf 77597520) .empty) (.leaf 161164080)) (.node 698377680 (.leaf 465585120) (.leaf 825355440))) (.node 1502570160 (.node 1163962800 (.node 1105764660 (.leaf 1060499440) .empty) (.leaf 1396755360)) (.node 1841177520 (.leaf 1629547920) (.leaf 2095133040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2847232080 (.node 2361181680 (.node 2193150960 (.node 2179784880 (.leaf 2172730560) .empty) (.leaf 2211529320)) (.node 2707745040 (.leaf 2394437760) (.leaf 2715913200))) (.node 3591656640 (.node 3078034960 (.leaf 2993047200) (.leaf 3181498320)) (.node 3624912720 (.leaf 3601437840) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2120998880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5199033840 (.node 4733448720 (.node 4190266080 (.node 4138534400 (.leaf 4112668560) .empty) (.leaf 4530501360)) (.node 4822131600 (.leaf 4806481680) (.leaf 5095570480))) (.node 6156069920 (.node 6052606560 (.leaf 6019350480) (.leaf 6130204080)) (.node 6207801600 (.leaf 6169002840) (.leaf 6213770640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7555176720 (.node 7158371220 (.node 6983776800 (.node 6750984240 (.leaf 6518191680) .empty) (.leaf 7113106000)) (.node 7243956720 (.leaf 7216569360) (.leaf 7249825440))) (.node 8070142080 (.node 7893784080 (.leaf 7848434880) (.leaf 7897039920)) (.node 8225337120 (.leaf 8147739600) (.leaf 8232391440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6285399120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4073869800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9311702400 (.node 9045653760 (.node 8768519760 (.node 8570998800 (.leaf 8449000560) .empty) (.leaf 8909606160)) (.node 9137107980 (.leaf 9130641520) (.leaf 9234104880))) (.node 10087677600 (.node 9777287520 (.node 9677519280 (.leaf 9580309200) .empty) (.leaf 9789539760)) (.node 10139409280 (.leaf 10126476360) (.leaf 10165275120))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11872420560 (.node 10874738160 (.node 10583107920 (.node 10320470160 (.leaf 10304133840) .empty) (.leaf 10786055280)) (.node 11251640400 (.leaf 11148177040) (.leaf 11263578480))) (.node 12156944800 (.node 12091519440 (.leaf 12071957040) (.leaf 12105213120)) (.node 12221609400 (.leaf 12182810640) (.leaf 12266377200))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10242872640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13946390640 (.node 13269175920 (.node 12803590800 (.node 12703822560 (.leaf 12570798240) .empty) (.leaf 13165712560)) (.node 13302432000 (.leaf 13296563280) (.leaf 13901041440))) (.node 14174480320 (.node 14083949880 (.leaf 13949646480) (.leaf 14122748640)) (.node 14284998000 (.leaf 14200346160) (.leaf 14355541200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15730125840 (.node 15189714540 (.node 14962212720 (.node 14898723840 (.leaf 14623605360) .empty) (.leaf 15183248080)) (.node 15364308960 (.leaf 15300820080) (.leaf 15632915760))) (.node 16140284160 (.node 15829894080 (.leaf 15734038320) (.leaf 16062686640)) (.node 16217881680 (.leaf 16179082920) (.leaf 16373076720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14532906960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12338005680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8447044320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17925027120 (.node 17316185040 (.node 17168451300 (.node 17097320240 (.leaf 16939082160) .empty) (.leaf 17200783600)) (.node 17559210240 (.leaf 17385928560) (.leaf 17900522640))) (.node 18856197360 (.node 18623404800 (.node 18390612240 (.leaf 18157819680) .empty) (.leaf 18756429120)) (.node 19114855760 (.leaf 18999454320) (.leaf 19147188060))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20585513520 (.node 20175355200 (.node 19942562640 (.node 19388294640 (.leaf 19355038560) .empty) (.leaf 20136556440)) (.node 20408147760 (.leaf 20252952720) (.leaf 20581601040))) (.node 21014819280 (.node 20682723600 (.leaf 20676211920) (.leaf 20951330400)) (.node 21235854640 (.leaf 21132391280) (.leaf 21353426640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19218319120 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22231689480 (.node 21960098160 (.node 21782732400 (.node 21692034000 (.leaf 21685522320) .empty) (.leaf 21786644880)) (.node 22115293200 (.leaf 22030641360) (.leaf 22192890720))) (.node 23013207360 (.node 22580878320 (.leaf 22365992880) (.leaf 22979951280)) (.node 23253390160 (.leaf 23149926800) (.leaf 23368791600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24982317360 (.node 24210426240 (.node 23977633680 (.node 23744841120 (.leaf 23611816800) .empty) (.leaf 24132828720)) (.node 24243682320 (.leaf 24224119920) (.leaf 24443218800))) (.node 25429163760 (.node 25167462320 (.leaf 25052060880) (.leaf 25199794620)) (.node 25496911440 (.leaf 25440901200) (.leaf 25995169200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23512048560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21416915520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27067425840 (.node 26538351840 (.node 26189163000 (.node 26176230080 (.leaf 26150364240) .empty) (.leaf 26227961760)) (.node 26735330160 (.leaf 26638120080) (.leaf 27003936960))) (.node 27406033200 (.node 27178531380 (.leaf 27081534480) (.leaf 27184997840)) (.node 27835338960 (.leaf 27744640560) (.leaf 27868595040))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29071682640 (.node 28418599440 (.node 28193765600 (.node 28167899760 (.leaf 28083247920) .empty) (.leaf 28245497280)) (.node 28467204480 (.leaf 28421855280) (.leaf 29065813920))) (.node 29564655120 (.node 29202533360 (.leaf 29099070000) (.leaf 29331862560)) (.node 29797447680 (.leaf 29664423360) (.leaf 30030240240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28012704720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 31116605520 (.node 30263032800 (.node 30185435280 (.node 30146636520 (.leaf 30107837760) .empty) (.leaf 30211301120)) (.node 30296288880 (.leaf 30276726480) (.leaf 30495825360))) (.node 31785138000 (.node 31493507760 (.leaf 31220068880) (.leaf 31582190640)) (.node 32202970800 (.leaf 32125373280) (.leaf 32241769560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33231137940 (.node 32787936720 (.node 32690726640 (.node 32590958400 (.leaf 32578706160) .empty) (.leaf 32714201520)) (.node 33093300240 (.leaf 33056543520) (.leaf 33134141040))) (.node 33599726160 (.node 33322592160 (.leaf 33237604400) (.leaf 33468407280)) (.node 33919245360 (.leaf 33797247120) (.leaf 33921201600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32280568320 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30101868720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 26072766720 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16927344720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35151676560 (.node 34471206000 (.node 34220506320 (.node 34194640480 (.leaf 34142908800) .empty) (.leaf 34298103840)) (.node 34519811040 (.leaf 34474461840) (.leaf 34813069200))) (.node 35850054240 (.node 35384469120 (.node 35255139920 (.leaf 35209874700) .empty) (.leaf 35617261680)) (.node 36154475280 (.leaf 36082846800) (.leaf 36160444320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37546114320 (.node 37014017040 (.node 36315639360 (.node 36238041840 (.leaf 36212176000) .empty) (.leaf 36348895440)) (.node 37188611460 (.leaf 37169212080) (.leaf 37272675440))) (.node 38177979840 (.node 37634797200 (.leaf 37561764240) (.leaf 37837744560)) (.node 38255577360 (.leaf 38229711520) (.leaf 38294376120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36199243080 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40007064240 (.node 39375198720 (.node 39186747600 (.node 38776589280 (.leaf 38766808080) .empty) (.leaf 39290210960)) (.node 39652332720 (.leaf 39521013840) (.leaf 39973808160))) (.node 40195515360 (.node 40175094960 (.leaf 40156716600) (.leaf 40188461040)) (.node 40527068400 (.leaf 40273112880) (.leaf 40689689040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42251849640 (.node 41542890480 (.node 41204283120 (.node 40971490560 (.leaf 40865675760) .empty) (.leaf 41437075680)) (.node 42135453360 (.leaf 41669868240) (.leaf 42213050880))) (.node 43221818640 (.node 42409326960 (.leaf 42401502000) (.leaf 42887552400)) (.node 43598720880 (.leaf 43241218020) (.leaf 43631976960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40738698000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38643564960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 89707297680 (.node 88980479280 (.node 88494428880 (.node 44230586400 (.leaf 43890351120) .empty) (.leaf 88502253840)) (.node 89334144900 (.leaf 89314745520) (.leaf 89691647760))) (.node 90789098400 (.node 89983278000 (.leaf 89724903840) (.leaf 90323513280)) (.node 91312881660 (.leaf 90922122720) (.leaf 91332281040))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 93011209200 (.node 92341048800 (.node 92152597680 (.node 92144772720 (.leaf 91666547280) .empty) (.leaf 92302250040)) (.node 92672601840 (.leaf 92418646320) (.leaf 92884231440))) (.node 93688423920 (.node 93349816560 (.leaf 93117024000) (.leaf 93582609120)) (.node 93864410640 (.leaf 93815401680) (.leaf 94027031280))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 91520732160 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 95910534720 (.node 95033085840 (.node 94547035440 (.node 94397383080 (.leaf 94358584320) .empty) (.leaf 94746571920)) (.node 95367352080 (.leaf 95178900960) (.leaf 95777510400))) (.node 96919302480 (.node 96376119840 (.leaf 96298522320) (.leaf 96716355120)) (.node 97007985360 (.leaf 96992335440) (.leaf 97281424240))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 98399624400 (.node 98316057840 (.node 98205204240 (.node 98197379280 (.leaf 97384887600) .empty) (.leaf 98238460320)) (.node 98354856600 (.leaf 98341923680) (.leaf 98393655360))) (.node 99169630560 (.node 98704045440 (.leaf 98471252880) (.leaf 98936838000)) (.node 99344224980 (.leaf 99298959760) (.leaf 99402423120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 97365488220 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 94280986800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 43765001280 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 100634854320 (.node 100359459200 (.node 100082893680 (.node 100079637840 (.leaf 100034288640) .empty) (.leaf 100333593360)) (.node 100418245200 (.leaf 100411190880) (.leaf 100632898080))) (.node 101231507520 (.node 100954373520 (.node 100946205360 (.leaf 100756852560) .empty) (.leaf 101085692400)) (.node 101419958640 (.leaf 101316495280) (.leaf 101460799440))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 102428726400 (.node 102273531360 (.node 101863373040 (.node 101839898160 (.leaf 101830116960) .empty) (.leaf 101963141280)) (.node 102351128880 (.leaf 102312330120) (.leaf 102376994720))) (.node 103334030800 (.node 102971909040 (.leaf 102768961680) (.leaf 103060591920)) (.node 104257810800 (.leaf 103437494160) (.leaf 104291066880))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 101497556160 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 105396831540 (.node 104756652000 (.node 104452230960 (.node 104446261920 (.leaf 104407463160) .empty) (.leaf 104523859440)) (.node 105222237120 (.leaf 104989444560) (.leaf 105351566320))) (.node 105793637040 (.node 105482417040 (.leaf 105455029680) (.leaf 105488285760)) (.node 106132244400 (.leaf 106086895200) (.leaf 106135500240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 106809459120 (.node 106541394960 (.node 106463797440 (.node 106386199920 (.leaf 106360334080) .empty) (.leaf 106470851760)) (.node 106687460880 (.leaf 106685504640) (.leaf 106718760720))) (.node 107375568300 (.node 107148066480 (.leaf 107006980080) (.leaf 107369101840)) (.node 107550162720 (.leaf 107472565200) (.leaf 107818769520))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 106308602400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 104368664400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 109057188240 (.node 108403735440 (.node 108364936680 (.node 108326137920 (.leaf 108015747840) .empty) (.leaf 108377869600)) (.node 108542594160 (.leaf 108481332960) (.leaf 108558930480))) (.node 109354305060 (.node 109124935920 (.leaf 109113198480) (.leaf 109179710640)) (.node 109490100720 (.leaf 109386637360) (.leaf 109502038800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 110809258560 (.node 110421270960 (.node 110343673440 (.node 110329979760 (.leaf 110310417360) .empty) (.leaf 110395405120)) (.node 110504837520 (.leaf 110460069720) (.leaf 110576466000))) (.node 111404172880 (.node 111042051120 (.leaf 110942282880) (.leaf 111185308080)) (.node 111540892320 (.leaf 111507636240) (.leaf 112139501760))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 110110880880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 113200673040 (.node 112594001520 (.node 112438806480 (.node 112361208960 (.leaf 112322410200) .empty) (.leaf 112523458320)) (.node 112862065680 (.leaf 112771367280) (.leaf 113137184160))) (.node 113602769280 (.node 113421708400 (.leaf 113318245040) (.leaf 113539280400)) (.node 113877887760 (.leaf 113871376080) (.leaf 113968586160))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 115439243920 (.node 115165805040 (.node 114417543240 (.node 114378744480 (.leaf 114301146960) .empty) (.leaf 114611537040)) (.node 115335780560 (.leaf 115177542480) (.leaf 115406911620))) (.node 115930694880 (.node 115697902320 (.leaf 115554645360) (.leaf 115797670560)) (.node 116163487440 (.leaf 116138982960) (.leaf 116396280000))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 113972498640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 112188106800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 107915979600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 99741030480 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34135854480 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 62 99 32280568320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (99 * (maximumGapScale / 10) : ℕ) 4112668560 =
      [0, 11639628000, 43920196320, 43920196320, 47800072320, 52766313600, 53231898720, 68906597760, 79770250560, 80701420800, 92961828960, 93117024000, 95910534720, 96220924800, 107860552800, 108481332960, 116861865120, 117172255200, 117637840320, 124932007200, 140917096320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 99 4112668560 = 32280568320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 62 99 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 62 99 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 62 99 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 62 99 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 62 99 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 62 99 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 62 99 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 62 99 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 62 99 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 62 99 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 62 99 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 62 99 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 62 99 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 62 99 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 62 99 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 62 99 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 62 99 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 62 99 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 62 99 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 62 99 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 62 99 20 phases = true := by
  decide +kernel

theorem exactSample_62_99 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((99 : ℕ) : ℝ)/10) =
      ((32280568320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 62 99 (by decide) 32280568320 4112668560 phases ?_ phasesBound witnessGap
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
