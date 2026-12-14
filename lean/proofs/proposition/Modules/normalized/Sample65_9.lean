import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 543182640 (.node 155195040 (.node 116396280 (.node 77597520 (.leaf 12252240) .empty) (.leaf 129329200)) (.node 275118480 (.leaf 232792560) (.leaf 506666160))) (.node 1460244240 (.node 1193061870 (.leaf 931170240) (.leaf 1330243200)) (.node 1862340480 (.leaf 1629547920) (.leaf 2153331180))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3425376240 (.node 2645370000 (.node 2302059760 (.node 2269727460 (.leaf 2250328080) .empty) (.leaf 2560718160)) (.node 3026303280 (.leaf 2760254640) (.leaf 3092815440))) (.node 3957473520 (.node 3757937040 (.leaf 3491888400) (.leaf 3785942160)) (.node 4267863600 (.leaf 4090497840) (.leaf 4306662360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2198596400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5383327950 (.node 4696932240 (.node 4423058640 (.node 4384259880 (.leaf 4345461120) .empty) (.leaf 4465384560)) (.node 5121436320 (.leaf 4733448720) (.leaf 5217292080))) (.node 6052606560 (.node 5650510320 (.leaf 5520509280) (.leaf 5819814000)) (.node 6440594160 (.leaf 6388862480) (.leaf 6459993540))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7976208240 (.node 7216569360 (.node 6835636080 (.leaf 6750984240) (.leaf 6950520720)) (.node 7682154480 (.leaf 7615642320) (.leaf 7948203120))) (.node 8458129680 (.node 8147739600 (.leaf 8020761840) (.leaf 8280763920)) (.node 8535727200 (.leaf 8496928440) (.leaf 8574525960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6492325840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4319595280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10242872640 (.node 9573594030 (.node 9311702400 (.node 8923714800 (.leaf 8887198320) .empty) (.leaf 9407558160)) (.node 9840776400 (.leaf 9710775360) (.leaf 10010080080))) (.node 10650259620 (.node 10579128560 (.leaf 10375896960) (.leaf 10630860240)) (.node 10941250320 (.leaf 10682591920) (.leaf 11025902160))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12471030000 (.node 11872420560 (.node 11749898160 (.leaf 11406835440) (.leaf 11805908400)) (.node 12211027920 (.leaf 12138469200) (.leaf 12338005680))) (.node 12751859120 (.node 12687194520 (.leaf 12648395760) (.leaf 12725993280)) (.node 12803590800 (.leaf 12764792040) (.leaf 13269175920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11057646600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14821126320 (.node 14200346160 (.node 14031042480 (.node 13901041440 (.leaf 13763860110) .empty) (.leaf 14118184080)) (.node 14566163040 (.leaf 14433138720) (.leaf 14769394640))) (.node 15216168240 (.node 14872858000 (.leaf 14840525700) (.leaf 15131516400)) (.node 15917191290 (.leaf 15597101520) (.leaf 15940164240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16942125200 (.node 16528271760 (.node 16328735280 (.leaf 16062686640) (.leaf 16401294000)) (.node 16877460600 (.leaf 16661296080) (.leaf 16916259360))) (.node 17459442000 (.node 16993856880 (.leaf 16955058120) (.leaf 17326417680)) (.node 18221308560 (.leaf 17788090320) (.leaf 18235417200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15996174480 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13597824240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8613324720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19406434320 (.node 19030791780 (.node 18756429120 (.node 18623404800 (.leaf 18390612240) .empty) (.leaf 19011392400)) (.node 19114855760 (.leaf 19063124080) (.leaf 19321782480))) (.node 20186440560 (.node 19787367600 (.leaf 19713854160) (.leaf 20107457370)) (.node 20519001360 (.leaf 20252952720) (.leaf 20591560080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21649708080 (.node 21145324200 (.node 21106525440 (.node 21067726680 (.leaf 20851562160) .empty) (.leaf 21132391280)) (.node 21184122960 (.leaf 21158257120) (.leaf 21516683760))) (.node 22580878320 (.node 22425683280 (.leaf 21776685840) (.leaf 22498716240)) (.node 22946695200 (.leaf 22813670880) (.leaf 23019076080))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20718537840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24443218800 (.node 23596700400 (.node 23305121840 (.node 23253390160 (.leaf 23221057860) .empty) (.leaf 23356853520)) (.node 24297723450 (.leaf 23904120240) (.leaf 24376706640))) (.node 25041828240 (.node 24781826160 (.leaf 24709267440) (.leaf 24908803920)) (.node 25296791520 (.leaf 25257992760) (.leaf 25335590280))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26771144400 (.node 25966951920 (.node 25706949840 (.leaf 25374389040) (.leaf 25839974160)) (.node 26615949360 (.leaf 26189163000) (.leaf 26688982320))) (.node 27391924560 (.node 27136961280 (.leaf 27003936960) (.leaf 27209342160)) (.node 27443656240 (.leaf 27411323940) (.leaf 27495387920))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25348523200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23201658480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 29099070000 (.node 28323094800 (.node 27786966480 (.node 27677810160 (.leaf 27547119600) .empty) (.leaf 27935107200)) (.node 28566972720 (.leaf 28487989530) (.leaf 28972092240))) (.node 29525856360 (.node 29448258840 (.leaf 29232094320) (.leaf 29487057600)) (.node 29564655120 (.leaf 29538789280) (.leaf 29603453880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31399608240 (.node 30806215440 (.node 30030240240 (.leaf 29897215920) (.leaf 30157218000)) (.node 31194203040 (.leaf 30961410480) (.leaf 31327227360))) (.node 31685654000 (.node 31601590020 (.leaf 31582190640) (.leaf 31633922320)) (.node 31737385680 (.leaf 31717986300) (.leaf 31868076240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29642252640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 33677323680 (.node 32678255610 (.node 32125373280 (.node 31992348960 (.leaf 31977232560) .empty) (.leaf 32513360880)) (.node 33289336080 (.leaf 33162358320) (.leaf 33422360400))) (.node 67609610640 (.node 33754921200 (.leaf 33716122440) (.leaf 67523536080)) (.node 67942171440 (.leaf 67742634960) (.leaf 68208220080))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 69501512080 (.node 69054738480 (.node 68673805200 (.leaf 68607293040) (.leaf 68939853840)) (.node 69430381020 (.leaf 69139390320) (.leaf 69449780400))) (.node 69837768000 (.node 69553243760 (.leaf 69546777300) (.leaf 69604975440)) (.node 70369865280 (.leaf 70239864240) (.leaf 70507046610))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 68274732240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31919968080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27527720220 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18308450160 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 71622510960 (.node 71544913440 (.node 71424990000 (.node 71193442320 (.leaf 71156925840) .empty) (.leaf 71467315920)) (.node 71583712200 (.leaf 71570779280) (.leaf 71596645120))) (.node 71799876720 (.node 71700108480 (.leaf 71687856240) (.leaf 71713802160)) (.node 72398486160 (.leaf 71932901040) (.leaf 72464998320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 73737043380 (.node 73329656400 (.node 73130119920 (.node 72864071280 (.leaf 72797559120) .empty) (.leaf 73245004560)) (.node 73640046480 (.leaf 73620647100) (.leaf 73691778160))) (.node 74560131360 (.node 73795241520 (.leaf 73743509840) (.leaf 74430130320)) (.node 75225252960 (.leaf 74959204320) (.leaf 75347191920))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 72660377790 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 76123167120 (.node 75786911200 (.node 75735179520 (.node 75657582000 (.leaf 75615256080) .empty) (.leaf 75773978280)) (.node 75890374560 (.leaf 75812777040) (.leaf 75904068240))) (.node 76800381840 (.node 76588752240 (.leaf 76424428080) (.leaf 76655264400)) (.node 76987825200 (.leaf 76850643870) (.leaf 77054337360))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 78620396400 (.node 77882044240 (.node 77810913180 (.leaf 77519922480) (.leaf 77830312560)) (.node 77933775920 (.leaf 77927309460) (.leaf 77985507600))) (.node 79415519040 (.node 78761482800 (.leaf 78750397440) (.leaf 79149470400)) (.node 79651812240 (.leaf 79537458000) (.leaf 79805522160))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 77320386000 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 75461546160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 80614694160 (.node 80041841880 (.node 79977177280 (.node 79964244360 (.leaf 79925445600) .empty) (.leaf 80003043120)) (.node 80094334320 (.leaf 80080640640) (.leaf 80313433200))) (.node 81040909950 (.node 80845530480 (.leaf 80779018320) (.leaf 80990647920)) (.node 81244603440 (.leaf 81178091280) (.leaf 81510652080))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 83106943920 (.node 82124042000 (.node 82072310320 (.leaf 82020578640) (.leaf 82117575540)) (.node 82810662480 (.leaf 82175773680) (.leaf 82951748880))) (.node 83995788240 (.node 83425502160 (.leaf 83339736480) (.leaf 83605785120)) (.node 84115711680 (.leaf 84038114160) (.leaf 84154510440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 81710188560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 85368357360 (.node 85035796560 (.node 84804960240 (.node 84270906720 (.leaf 84232107960) .empty) (.leaf 84969284400)) (.node 85231176030 (.leaf 85180914000) (.leaf 85325320080))) (.node 86033478960 (.node 85700918160 (.leaf 85434869520) (.leaf 85900454640)) (.node 86262576400 (.leaf 86210844720) (.leaf 86307841620))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 87796051200 (.node 87142014960 (.node 86715228600 (.leaf 86366039760) (.leaf 87000928560)) (.node 87530002560 (.leaf 87297210000) (.leaf 87615768240))) (.node 88344776520 (.node 88228380240 (.leaf 88186054320) (.leaf 88305977760)) (.node 88409441120 (.leaf 88383575280) (.leaf 88422374040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 86314308080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 84193309200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 79847848080 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 89625135600 (.node 89371180080 (.node 89159550480 (.node 88995226320 (.leaf 88849160400) .empty) (.leaf 89226062640)) (.node 89515586160 (.leaf 89421442110) (.leaf 89558623440))) (.node 90401110800 (.node 90090720720 (.leaf 89891184240) (.leaf 90223745040)) (.node 90498107700 (.leaf 90452842480) (.leaf 90504574160))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 92418646320 (.node 91574773290 (.node 91389458160 (.leaf 91332281040) (.leaf 91487476080)) (.node 91986317280 (.leaf 91720268640) (.leaf 92376320400))) (.node 92612640120 (.node 92573841360 (.leaf 92535042600) (.leaf 92599707200)) (.node 93039426480 (.leaf 92651438880) (.leaf 93416328720))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 90556305840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 94688373780 (.node 94280986800 (.node 94081450320 (.node 93815401680 (.leaf 93705852240) .empty) (.leaf 94226212080)) (.node 94591376880 (.leaf 94414011120) (.leaf 94643108560))) (.node 95579724240 (.node 94746571920 (.leaf 94694840240) (.leaf 95522547120)) (.node 95765039370 (.leaf 95677742160) (.leaf 95910534720))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 96841704960 (.node 96764107440 (.node 96608912400 (.leaf 96566586480) (.leaf 96725308680)) (.node 96802906200 (.leaf 96789973280) (.leaf 96815839120))) (.node 98005667760 (.node 97751712240 (.leaf 97229692560) (.leaf 97896118320)) (.node 98416478160 (.leaf 98271716400) (.leaf 98471252880))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 96176583360 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 93561446160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 100100800800 (.node 99353414160 (.node 98885106320 (.node 98878639860 (.leaf 98833374640) .empty) (.leaf 98936838000)) (.node 99868008240 (.leaf 99712813200) (.leaf 99955305450))) (.node 100915574760 (.node 100756852560 (.leaf 100366849440) (.leaf 100799178480)) (.node 100993172280 (.leaf 100954373520) (.leaf 101006105200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 102794543280 (.node 102195933840 (.node 101846745000 (.leaf 101419958640) (.leaf 101941978320)) (.node 102606744240 (.leaf 102461982480) (.leaf 102661518960))) (.node 103178835760 (.node 103075372400 (.leaf 103068905940) (.leaf 103127104080)) (.node 103543680240 (.leaf 103185302220) (.leaf 103592689200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 101031971040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 105261035880 (.node 105144639600 (.node 104312229840 (.node 104145571530 (.leaf 104058274320) .empty) (.leaf 105105840840)) (.node 105196371280 (.leaf 105183438360) (.leaf 105222237120))) (.node 106386199920 (.node 105610224720 (.leaf 105299834640) (.leaf 106132244400)) (.node 106797010320 (.leaf 106652248560) (.leaf 106851785040))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 107982491760 (.node 107369101840 (.node 107265638480 (.leaf 107259172020) (.leaf 107317370160)) (.node 107649930960 (.leaf 107375568300) (.leaf 107782955280))) (.node 109024515600 (.node 108335837610 (.leaf 108248540400) (.leaf 108502495920)) (.node 109373704440 (.leaf 109334905680) (.leaf 109412503200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 106984809360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 103792225680 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 98604277200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 88461172800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 70768938240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 9 33522128640) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 16295479200, 16295479200, 22348085760, 22348085760, 55870214400, 55870214400, 56335799520, 72631278720, 72631278720, 74959204320, 74959204320, 92185853760, 116861865120, 116861865120, 123380056800, 123380056800, 123845641920, 142003461600, 142003461600, 150383993760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 9 25374389040 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 9 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 9 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 9 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 9 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 9 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 9 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 9 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 9 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 9 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 9 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 9 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 9 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 9 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 9 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 9 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 9 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 9 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 9 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 9 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 9 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 9 20 phases = true := by
  decide +kernel

theorem exactSample_65_9 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 9 (by decide) 33522128640 25374389040 phases ?_ phasesBound witnessGap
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
