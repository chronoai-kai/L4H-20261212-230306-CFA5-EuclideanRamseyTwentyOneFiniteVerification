import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 853572720 (.node 465585120 (.node 232792560 (.node 116396280 (.leaf 77597520) .empty) (.leaf 304421040)) (.node 613725840 (.leaf 598609440) (.leaf 798145920))) (.node 1271405520 (.node 952333200 (.leaf 931170240) (.leaf 1163962800)) (.node 1862340480 (.leaf 1707145440) (.leaf 1903421520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2948705760 (.node 2427693840 (.node 2238390000 (.leaf 2095133040) (.leaf 2327925600)) (.node 2560718160 (.leaf 2536213680) (.leaf 2793510720))) (.node 3534214320 (.node 3336693360 (.leaf 3026303280) (.leaf 3491888400)) (.node 3724680960 (.leaf 3601437840) (.leaf 3857705280))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2028620880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5162517360 (.node 4423058640 (.node 4190266080 (.leaf 4057241760) (.leaf 4211429040)) (.node 4539454920 (.leaf 4530501360) (.leaf 5121436320))) (.node 5587021440 (.node 5354228880 (.leaf 5287716720) (.leaf 5497485840)) (.node 5795309520 (.leaf 5686789680) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6595789200 (.node 6207801600 (.leaf 6085862640) (.leaf 6285399120)) (.node 6793310160 (.leaf 6750984240) (.leaf 6860533680))) (.node 7449361920 (.node 7131917520 (.leaf 7116801120) (.leaf 7316337600)) (.node 7515874080 (.leaf 7470524880) (.leaf 7789597200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6052606560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3872821680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9078909840 (.node 8613324720 (.node 8380532160 (.leaf 7914947040) (.leaf 8546812560)) (.node 8846117280 (.leaf 8756581680) (.leaf 8945885520))) (.node 9544494960 (.node 9344958480 (.leaf 9311702400) (.leaf 9466897440)) (.node 9854885040 (.leaf 9723566160) (.leaf 9887557680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11048693040 (.node 10391013360 (.node 10119629520 (.leaf 10052406000) (.leaf 10242872640)) (.node 10708457760 (.leaf 10575433440) (.leaf 10774969920))) (.node 11639628000 (.node 11174042880 (.leaf 11057646600) (.leaf 11562030480)) (.node 11872420560 (.leaf 11817645840) (.leaf 12015677520))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10010080080 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13146653520 (.node 12604054320 (.node 12338005680 (.leaf 12204981360) (.leaf 12570798240)) (.node 12982662000 (.leaf 12803590800) (.leaf 13113980880))) (.node 13501968480 (.node 13311501840 (.leaf 13269175920) (.leaf 13378725360)) (.node 13834529280 (.leaf 13650109200) (.leaf 13967553600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15464077200 (.node 15076741680 (.node 14433138720 (.leaf 14316742440) (.leaf 14821126320)) (.node 15274773360 (.leaf 15131516400) (.leaf 15364308960))) (.node 16231990320 (.node 15829894080 (.leaf 15597101520) (.leaf 15863150160)) (.node 16295479200 (.leaf 16241757840) (.leaf 16373076720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14034065760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12105213120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7798550760 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17575838280 (.node 17226649440 (.node 16909205040 (.node 16761064320 (.leaf 16570597680) .empty) (.leaf 17093625120)) (.node 17293161600 (.leaf 17238901680) (.leaf 17492698080))) (.node 18390612240 (.node 18080222160 (.leaf 17692234560) (.leaf 18335837520)) (.node 18533869200 (.leaf 18468209760) (.leaf 18623404800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20020160160 (.node 19491086160 (.node 19088989920 (.leaf 18856197360) (.leaf 19122246000)) (.node 19787367600 (.leaf 19500853680) (.leaf 19829693520))) (.node 20485745280 (.node 20168300880 (.leaf 20033853840) (.leaf 20467838160)) (.node 20552257440 (.leaf 20497997520) (.leaf 20751793920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18723173040 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21998896920 (.node 21727305600 (.node 21594933360 (.leaf 21339318000) (.leaf 21649708080)) (.node 21882500640 (.leaf 21792965040) (.leaf 21982268880))) (.node 22750182000 (.node 22348085760 (.leaf 22115293200) (.leaf 22381341840)) (.node 23046463440 (.leaf 22759949520) (.leaf 23088789360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24590245680 (.node 23811353280 (.node 23726934000 (.leaf 23292949680) (.leaf 23744841120)) (.node 24210426240 (.leaf 24010889760) (.leaf 24443218800))) (.node 25141596480 (.node 24908803920 (.leaf 24598413840) (.leaf 24986401440)) (.node 25257992760 (.leaf 25241364720) (.leaf 25374389040))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23279256000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20951330400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26538351840 (.node 26039510640 (.node 26009277840 (.leaf 25640437680) (.leaf 26019045360)) (.node 26305559280 (.leaf 26227961760) (.leaf 26347885200))) (.node 27003936960 (.node 26771144400 (.leaf 26552045520) (.leaf 26986029840)) (.node 27081534480 (.leaf 27070449120) (.leaf 27269985600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28517088600 (.node 28167899760 (.node 27849341520 (.leaf 27702314640) (.leaf 27857509680)) (.node 28400692320 (.leaf 28250061840) (.leaf 28500460560))) (.node 28929766320 (.node 28866277440 (.leaf 28633484880) (.leaf 28899533520)) (.node 29278141200 (.leaf 29268373680) (.leaf 29298606480))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27469522080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30340630320 (.node 29811141360 (.node 29606981040 (.leaf 29564655120) (.leaf 29797447680)) (.node 30245125680 (.leaf 30030240240) (.leaf 30263032800))) (.node 31116605520 (.node 30728617920 (.leaf 30529081440) (.leaf 30961410480)) (.node 31426995600 (.leaf 31212110160) (.leaf 31509157680))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32557702320 (.node 32158629360 (.node 31941589680 (.leaf 31892580720) (.leaf 32125373280)) (.node 32527469520 (.leaf 32188862160) (.leaf 32537237040))) (.node 33056543520 (.node 32823750960 (.leaf 32746153440) (.leaf 32866076880)) (.node 33504221520 (.leaf 33289336080) (.leaf 33522128640))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31776184440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29487057600 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25607181600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16528271760 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34918884000 (.node 34375701360 (.node 33987713760 (.node 33788177280 (.leaf 33754921200) .empty) (.leaf 34220506320)) (.node 34686091440 (.leaf 34471206000) (.leaf 34768253520))) (.node 35384469120 (.node 35151676560 (.leaf 35035280280) (.leaf 35200685520)) (.node 35447958000 (.leaf 35417725200) (.leaf 35786565360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36858822000 (.node 36466269840 (.node 36082846800 (.leaf 35850054240) (.leaf 36315639360)) (.node 36763317360 (.leaf 36548431920) (.leaf 36781224480))) (.node 74726411760 (.node 37047273120 (.leaf 37014017040) (.leaf 37246809600)) (.node 75191996880 (.leaf 74959204320) (.leaf 75325021200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35816798160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 76123167120 (.node 75849293520 (.node 75657582000 (.leaf 75514325040) (.leaf 75724094160)) (.node 76045569600 (.leaf 75890374560) (.leaf 76049653680))) (.node 76821544800 (.node 76588752240 (.leaf 76481309520) (.leaf 76800381840)) (.node 76954569120 (.leaf 76899142320) (.leaf 77138989200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 77752715040 (.node 77519922480 (.node 77353642080 (.leaf 77287129920) (.leaf 77448294000)) (.node 77636318760 (.leaf 77547309840) (.leaf 77675117520))) (.node 78584117040 (.node 78218300160 (.leaf 77985507600) (.leaf 78451092720)) (.node 78983190000 (.leaf 78683885280) (.leaf 79108389360))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 77154105600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 75424789440 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 80080640640 (.node 79720870320 (.node 79308749520 (.leaf 79304665440) (.leaf 79382262960)) (.node 79847848080 (.leaf 79740405360) (.leaf 80059477680))) (.node 80413201440 (.node 80313433200 (.leaf 80158238160) (.leaf 80398085040)) (.node 80612737920 (.leaf 80546225760) (.leaf 80707389840))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 81942981120 (.node 81011810880 (.node 80895414600 (.leaf 80806405680) (.leaf 80934213360)) (.node 81710188560 (.leaf 81477396000) (.leaf 81843212880))) (.node 82979966160 (.node 82408566240 (.leaf 82242285840) (.leaf 82641358800)) (.node 83106943920 (.leaf 82999501200) (.leaf 83318573520))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 80779018320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 83966485680 (.node 83657180880 (.node 83417334000 (.leaf 83400997680) (.leaf 83572529040)) (.node 83805321600 (.leaf 83672297280) (.leaf 83871833760))) (.node 84193309200 (.node 84065501520 (.leaf 84038114160) (.leaf 84154510440)) (.node 84933470160 (.leaf 84270906720) (.leaf 84969284400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 86258597040 (.node 85763517840 (.node 85501381680 (.leaf 85202076960) (.leaf 85667662080)) (.node 86133247200 (.leaf 85900454640) (.leaf 86239062000))) (.node 86660093520 (.node 86577669360 (.leaf 86366039760) (.leaf 86598832320)) (.node 86831624880 (.leaf 86676429840) (.leaf 86931393120))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 85102308720 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 83339736480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 79149470400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 88192566000 (.node 87330466080 (.node 87297210000 (.node 87225581520 (.leaf 87130929600) .empty) (.leaf 87324597360)) (.node 87452405040 (.leaf 87413606280) (.leaf 87530002560))) (.node 88461172800 (.node 88305977760 (.leaf 88228380240) (.leaf 88361404560)) (.node 88926757920 (.leaf 88760477520) (.leaf 89022613680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 90390025440 (.node 89857928160 (.node 89625135600 (.leaf 89498157840) (.leaf 89836765200)) (.node 90090720720 (.leaf 89935525680) (.leaf 90323513280))) (.node 90711500880 (.node 90556305840 (.leaf 90484677360) (.leaf 90589561920)) (.node 90789098400 (.leaf 90752341680) (.leaf 91451661840))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 89159550480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 92884231440 (.node 92185853760 (.node 91836664920 (.leaf 91720268640) (.leaf 92019573360)) (.node 92418646320 (.leaf 92281709520) (.leaf 92757253680))) (.node 93349816560 (.node 93117024000 (.leaf 93095861040) (.leaf 93194621520)) (.node 93649121280 (.leaf 93582609120) (.leaf 93743773200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 94979364480 (.node 94011437520 (.node 93970596720 (.leaf 93848657760) (.leaf 93979725840)) (.node 94710757680 (.leaf 94048194240) (.leaf 94824169440))) (.node 95540805360 (.node 95278669200 (.leaf 95095760760) (.leaf 95444949600)) (.node 96016349520 (.leaf 95677742160) (.leaf 96065729760))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 93815401680 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 91565073600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 97074497520 (.node 96608912400 (.node 96376119840 (.leaf 96354956880) (.leaf 96453717360)) (.node 96908217120 (.leaf 96841704960) (.leaf 97002869040))) (.node 97969853520 (.node 97238821680 (.leaf 97107753600) (.leaf 97307290080)) (.node 98238460320 (.leaf 98103685680) (.leaf 98354856600))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 100100800800 (.node 99324825600 (.node 98936838000 (.leaf 98704045440) (.leaf 99275445360)) (.node 99635215680 (.leaf 99402423120) (.leaf 99712813200))) (.node 100566385920 (.node 100366849440 (.leaf 100333593360) (.leaf 100497917520)) (.node 101362781520 (.leaf 101228949360) (.leaf 101613952440))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 98537765040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 103359896640 (.node 102583921440 (.node 102195933840 (.leaf 101963141280) (.leaf 102534541200)) (.node 102894311520 (.leaf 102661518960) (.leaf 102971909040))) (.node 103825481760 (.node 103625945280 (.leaf 103592689200) (.leaf 103757013360)) (.node 104679054480 (.leaf 104488045200) (.leaf 104756652000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 105854102640 (.node 105222237120 (.node 105055956720 (.leaf 104989444560) (.leaf 105116422320)) (.node 105687822240 (.leaf 105455029680) (.leaf 105793637040))) (.node 106422014160 (.node 106153407360 (.leaf 105920614800) (.leaf 106231004880)) (.node 106885041120 (.leaf 106618992480) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104873048280 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 101796860880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 96143327280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 87064417440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33599726160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 60 7 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 27469522080 =
      [0, 3724680960, 7216569360, 7216569360, 39807527760, 39807527760, 42601038480, 55870214400, 55870214400, 59362102800, 59362102800, 65880294480, 78218300160, 94979364480, 94979364480, 101264763600, 110576466000, 121052131200, 121052131200, 134088514560, 134088514560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 7 27469522080 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 60 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 60 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 60 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 60 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 60 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 60 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 60 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 60 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 60 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 60 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 60 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 60 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 60 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 60 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 60 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 60 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 60 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 60 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 60 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 60 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 60 7 20 phases = true := by
  decide +kernel

theorem exactSample_60_7 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 60 7 (by decide) 32590958400 27469522080 phases ?_ phasesBound witnessGap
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
