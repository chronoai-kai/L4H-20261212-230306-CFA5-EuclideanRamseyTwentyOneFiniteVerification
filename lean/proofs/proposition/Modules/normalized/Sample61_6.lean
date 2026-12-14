import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 827706880 (.node 563603040 (.node 413853440 (.node 232792560 (.leaf 66512160) .empty) (.leaf 465585120)) (.node 698377680 (.leaf 644656320) (.leaf 731633760))) (.node 1287205920 (.node 1015822080 (.node 989368380 (.leaf 895356000) .empty) (.leaf 1241560320)) (.node 1319157840 (.leaf 1314593280) (.leaf 1484052570))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3207364160 (.node 2494206000 (.node 2128389120 (.node 2073970080 (.leaf 1978736760) .empty) (.leaf 2224462240)) (.node 2860022880 (.leaf 2638315680) (.leaf 2948705760))) (.node 3491888400 (.node 3357113760 (.leaf 3259095840) (.leaf 3438167040)) (.node 3688866720 (.leaf 3621217600) (.leaf 3782879100))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4921899840 (.node 4277563290 (.node 4112668560 (.node 4080716640 (.leaf 4035071040) .empty) (.leaf 4256778240)) (.node 4772247480 (.leaf 4655851200) (.leaf 4867480800))) (.node 5653533600 (.node 5287716720 (.leaf 5017972960) (.leaf 5431826400)) (.node 5980978080 (.leaf 5742216480) (.leaf 6052606560))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7449361920 (.node 6828581760 (.node 6576389820 (.node 6414728320 (.leaf 6285399120) .empty) (.leaf 6602843520)) (.node 6906179280 (.leaf 6874227360) (.leaf 7050288960))) (.node 7811483680 (.node 7660991520 (.leaf 7565758200) (.leaf 7715410560)) (.node 8037469440 (.leaf 7914947040) (.leaf 8081227440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6231677760 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3809332800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9396354240 (.node 8774488800 (.node 8555126580 (.node 8535727200 (.leaf 8447044320) .empty) (.leaf 8716788080)) (.node 9025188480 (.leaf 8846117280) (.leaf 9078909840))) (.node 9843799680 (.node 9667738080 (.node 9640350720 (.leaf 9622092480) .empty) (.leaf 9699690000)) (.node 10359268920 (.leaf 10242872640) (.leaf 10454502240))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11329237920 (.node 10874738160 (.node 10830980160 (.node 10708457760 (.leaf 10604994400) .empty) (.leaf 10853953110)) (.node 11131716960 (.leaf 11018847840) (.leaf 11240555040))) (.node 11639628000 (.node 11510298800 (.leaf 11348637300) (.leaf 11567999520)) (.node 11872420560 (.leaf 11818699200) (.leaf 12189864960))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10508921280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13812358560 (.node 13152779640 (.node 12637310400 (.node 12493200720 (.leaf 12433861440) .empty) (.leaf 13036383360)) (.node 13501968480 (.leaf 13398505120) (.leaf 13647463830))) (.node 14142148020 (.node 14034065760 (.leaf 13925227680) (.leaf 14122748640)) (.node 14361510240 (.leaf 14303809520) (.leaf 14399882640))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15430821120 (.node 14983375680 (.node 14765699520 (.node 14665931280 (.leaf 14612209920) .empty) (.leaf 14898723840)) (.node 15227372160 (.leaf 15209113920) (.leaf 15286711440))) (.node 16192015840 (.node 15829894080 (.leaf 15511335840) (.leaf 15946290360)) (.node 16440974550 (.leaf 16295479200) (.leaf 16605869280))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14433138720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12415603200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8225337120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17692234560 (.node 17155020960 (.node 16916259360 (.node 16904321280 (.leaf 16827576480) .empty) (.leaf 16935658740)) (.node 17459442000 (.leaf 17193393360) (.leaf 17559210240))) (.node 18020882880 (.node 17993495520 (.node 17925027120 (.leaf 17776886400) .empty) (.leaf 18002624640)) (.node 18304846560 (.leaf 18224331840) (.leaf 18623404800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19813233440 (.node 19512249120 (.node 19234485270 (.node 19088989920 (.leaf 18985526560) .empty) (.leaf 19399380000)) (.node 19697832000 (.leaf 19621087200) (.leaf 19729169460))) (.node 20252952720 (.node 19986904080 (.leaf 19948531680) (.leaf 20058958920)) (.node 20485745280 (.leaf 20352720960) (.leaf 20570397120))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18739801080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22192890720 (.node 21533311800 (.node 21017842560 (.node 20796135360 (.leaf 20787006240) .empty) (.leaf 21416915520)) (.node 21882500640 (.leaf 21766104360) (.leaf 22027995990))) (.node 22522680180 (.node 22414597920 (.leaf 22305759840) (.leaf 22491342720)) (.node 22742042400 (.leaf 22606744160) (.leaf 22780414800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24041122560 (.node 23363907840 (.node 23146231680 (.node 23046463440 (.leaf 22985202240) .empty) (.leaf 23279256000)) (.node 23580516960 (.leaf 23512048560) (.leaf 23589646080))) (.node 24676011360 (.node 24494950480 (.leaf 24326822520) (.leaf 24542987040)) (.node 25099270560 (.leaf 24986401440) (.leaf 25208108640))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22852469640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20718537840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26072766720 (.node 25645980360 (.node 25535553120 (.node 25400254880 (.leaf 25316190900) .empty) (.leaf 25573925520)) (.node 25839974160 (.leaf 25778712960) (.leaf 25939742400))) (.node 26383156800 (.node 26346640320 (.leaf 26305559280) (.leaf 26374027680)) (.node 27120333240 (.leaf 26834633280) (.leaf 27288461200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28367436240 (.node 28001619360 (.node 27827664480 (.node 27779912160 (.leaf 27469522080) .empty) (.leaf 27892781280)) (.node 28109701620 (.leaf 28078364160) (.leaf 28193765600))) (.node 28733253120 (.node 28604385810 (.leaf 28439491080) (.leaf 28633484880)) (.node 29099070000 (.leaf 28866277440) (.leaf 29140151040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27336497760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30686292000 (.node 30263032800 (.node 30081971920 (.node 29913843960 (.leaf 29628144000) .empty) (.leaf 30130008480)) (.node 30573422880 (.leaf 30459068640) (.leaf 30621175200))) (.node 30987276320 (.node 30871874880 (.leaf 30795130080) (.leaf 30903212340)) (.node 31233001800 (.leaf 31160946960) (.leaf 31349398080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 33056543520 (.node 31970178240 (.node 31892580720 (.node 31659788160 (.leaf 31526763840) .empty) (.leaf 31933661760)) (.node 32421654720 (.leaf 32384031680) (.leaf 32923519200))) (.node 33479802720 (.node 33366933600 (.leaf 33252579360) (.leaf 33414685920)) (.node 33696723060 (.leaf 33665385600) (.leaf 33780787040))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31397896530 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29176667520 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25284853440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16718738400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35051908320 (.node 34686091440 (.node 34320274560 (.node 34191407250 (.leaf 34142908800) .empty) (.leaf 34453298880)) (.node 34727172480 (.leaf 34699785120) (.leaf 34763688960))) (.node 35850054240 (.node 35591395840 (.node 35215165440 (.leaf 35177542400) .empty) (.leaf 35717029920)) (.node 36160444320 (.leaf 35966450520) (.leaf 36208196640))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37113785280 (.node 36820023240 (.node 36490233780 (.node 36458896320 (.leaf 36315639360) .empty) (.leaf 36574297760)) (.node 36950528160 (.leaf 36936419520) (.leaf 36984917970))) (.node 37557199680 (.node 37479602160 (.leaf 37246809600) (.leaf 37493295840)) (.node 37932935040 (.leaf 37845419040) (.leaf 37971053120))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36273313440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39367808480 (.node 38953955040 (.node 38643564960 (.node 38510540640 (.leaf 38384906560) .empty) (.leaf 38751007680)) (.node 39109150080 (.leaf 39001707360) (.leaf 39283744500))) (.node 39778428690 (.node 39729930240 (.leaf 39613533960) (.leaf 39744038880)) (.node 40040320320 (.leaf 39907296000) (.leaf 40273112880))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 41544518400 (.node 40816295520 (.node 40726445760 (.node 40638929760 (.leaf 40350710400) .empty) (.leaf 40802186880)) (.node 41304051360 (.leaf 41178417280) (.leaf 41437075680))) (.node 42161319200 (.node 41902660800 (.leaf 41795218080) (.leaf 42077255220)) (.node 42523440960 (.leaf 42407044680) (.leaf 42537549600))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 40286806560 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38008676160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 86852787840 (.node 86288442240 (.node 43052929920 (.node 42989026080 (.leaf 42833831040) .empty) (.leaf 43066623600)) (.node 86702295680 (.leaf 86432551920) (.leaf 86798368800))) (.node 87607600080 (.node 87442705350 (.node 87064417440 (.leaf 86948021160) .empty) (.leaf 87530002560)) (.node 87685197600 (.leaf 87612164640) (.leaf 87910935840))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 88860245760 (.node 88461172800 (.node 88195124160 (.node 88150782720 (.leaf 88031401920) .empty) (.leaf 88282101600)) (.node 88588150560 (.leaf 88512904480) (.leaf 88693965360))) (.node 89591879520 (.node 89226062640 (.leaf 88926757920) (.leaf 89495806400)) (.node 89741531880 (.leaf 89646298560) (.leaf 89857928160))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 87937389540 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 90988634880 (.node 90478708320 (.node 90401110800 (.node 90323513280 (.leaf 90249999840) .empty) (.leaf 90405675360)) (.node 90824912640 (.leaf 90730900260) (.leaf 90944293440))) (.node 91306415200 (.node 91075612320 (.leaf 91060689720) (.leaf 91254683520)) (.node 91487476080 (.leaf 91381661280) (.leaf 91653756480))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 93043510560 (.node 92535042600 (.node 92385390240 (.node 92289317120 (.leaf 92019573360) .empty) (.leaf 92439809280)) (.node 92767835160 (.leaf 92651438880) (.leaf 93029726790))) (.node 93199186080 (.node 93171798720 (.leaf 93117024000) (.leaf 93194621520)) (.node 93524410980 (.leaf 93367723680) (.leaf 93618423360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 91720268640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 90236216070 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42700806720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 95178900960 (.node 94175172000 (.node 94048194240 (.node 93854200440 (.leaf 93782145600) .empty) (.leaf 94099925920)) (.node 94513779360 (.leaf 94280986800) (.leaf 95082827840))) (.node 95544717840 (.node 95444949600 (.node 95328553320 (.leaf 95233320000) .empty) (.leaf 95496681280)) (.node 95965309440 (.leaf 95910534720) (.leaf 95988132240))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 97074497520 (.node 96647711160 (.node 96531314880 (.node 96411934080 (.leaf 96317921700) .empty) (.leaf 96575656320)) (.node 96893436640 (.leaf 96841704960) (.leaf 96968682720))) (.node 97876338560 (.node 97617680160 (.leaf 97307290080) (.leaf 97723866240)) (.node 98026830720 (.leaf 97972411680) (.leaf 98122064040))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 96161234400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 99324825600 (.node 98781642960 (.node 98704045440 (.node 98338228560 (.leaf 98290192000) .empty) (.leaf 98758820160)) (.node 99111432420 (.leaf 98954745120) (.leaf 99205444800))) (.node 99635215680 (.node 99441221880 (.leaf 99369167040) (.leaf 99606116610)) (.node 99762193440 (.leaf 99686947360) (.leaf 99868008240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 101497556160 (.node 100915574760 (.node 100765922400 (.node 100517376960 (.leaf 100411190880) .empty) (.leaf 100820341440)) (.node 101083702720 (.leaf 101031971040) (.leaf 101131739280))) (.node 101748255840 (.node 101552330880 (.leaf 101524943520) (.leaf 101575153680)) (.node 101998955520 (.leaf 101904943140) (.leaf 102118336320))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 100100800800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 98238460320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 103559433120 (.node 102661518960 (.node 102480458080 (.node 102399627330 (.leaf 102234732600) .empty) (.leaf 102555704160)) (.node 103204701600 (.leaf 102894311520) (.leaf 103385762480))) (.node 104318454240 (.node 103925250000 (.leaf 103825481760) (.leaf 104291066880)) (.node 104541766560 (.leaf 104368664400) (.leaf 104698453860))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 106352943840 (.node 105455029680 (.node 105273968800 (.node 105197732640 (.leaf 105193138050) .empty) (.leaf 105349214880)) (.node 105998212320 (.leaf 105687822240) (.leaf 106179273200))) (.node 107084577600 (.node 106718760720 (.leaf 106618992480) (.leaf 106968181320)) (.node 107162175120 (.leaf 107111964960) (.leaf 107335277280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 105028243320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 108972783920 (.node 108142725600 (.node 107991243360 (.node 107986648770 (.leaf 107821754040) .empty) (.leaf 108067479520)) (.node 108481332960 (.leaf 108248540400) (.leaf 108791723040))) (.node 109905475680 (.node 109512271440 (.leaf 109146454560) (.leaf 109878088320)) (.node 110128788000 (.leaf 109955685840) (.leaf 110285475300))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 112671599040 (.node 111274843680 (.node 110936236320 (.node 110860990240 (.leaf 110780159490) .empty) (.leaf 111042051120)) (.node 111939965280 (.leaf 111585233760) (.leaf 112305782160))) (.node 113654500960 (.node 113078986020 (.leaf 112922298720) (.leaf 113408775480)) (.node 113835561840 (.leaf 113729747040) (.leaf 114068354400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 110615264760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 107491964580 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 102162677760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 93737804160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34026512520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 6 33522128640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 34686091440 =
      [0, 698377680, 698377680, 17459442000, 17459442000, 23046463440, 25374389040, 25607181600, 25607181600, 59129310240, 59129310240, 67044257280, 75657582000, 81477396000, 81477396000, 92651438880, 92651438880, 105920614800, 114766732080, 114766732080, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 6 34686091440 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 6 20 phases = true := by
  decide +kernel

theorem exactSample_61_6 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 6 (by decide) 33522128640 34686091440 phases ?_ phasesBound witnessGap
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
