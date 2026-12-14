import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1338557220 (.node 931170240 (.node 465585120 (.node 129329200 (.leaf 0) .empty) (.leaf 876395520)) (.node 997682400 (.leaf 957036080) (.leaf 1330243200))) (.node 1862340480 (.node 1662804000 (.leaf 1396755360) (.leaf 1784742960)) (.node 2026664640 (.leaf 2007835830) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 3089792160 (.node 2835836640 (.node 2708858880 (.leaf 2677114440) .empty) (.leaf 2962814400)) (.node 3176933760 (.leaf 3103900800) (.leaf 3358864080))) (.node 4267863600 (.node 3879876000 (.leaf 3569485920) (.leaf 3983339360)) (.node 4582337760 (.leaf 4327202880) (.leaf 4655851200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2581881120 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5720045760 (.node 5383327950 (.node 5121436320 (.node 5054924160 (.leaf 4811046240) .empty) (.leaf 5160235080)) (.node 5587021440 (.leaf 5387484960) (.leaf 5638753120))) (.node 6518191680 (.node 6385167360 (.leaf 6052606560) (.leaf 6466460000)) (.node 7179812640 (.leaf 6750984240) (.leaf 7294166880))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8758820070 (.node 8081227440 (.node 7682154480 (.leaf 7643355720) (.leaf 7708020320)) (.node 8121873760 (.leaf 8089541460) (.leaf 8535727200))) (.node 9311702400 (.node 8949580640 (.leaf 8846117280) (.leaf 9112165920)) (.node 9396354240 (.leaf 9363434080) (.leaf 9428098680))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7416105840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4714049340 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10708457760 (.node 10126476360 (.node 9904265280 (.node 9777287520 (.leaf 9650309760) .empty) (.leaf 10109848320)) (.node 10442409120 (.leaf 10242872640) (.leaf 10604994400))) (.node 11174042880 (.node 11018847840 (.leaf 10927556640) (.leaf 11057646600)) (.node 11465033580 (.leaf 11432701280) (.leaf 11484432960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12546293760 (.node 12105213120 (.node 11911219320 (.leaf 11872420560) (.leaf 12077825760)) (.node 12138469200 (.leaf 12134312190) (.leaf 12260408160))) (.node 13228094880 (.node 13088115040 (.leaf 12803590800) (.leaf 13191578400)) (.node 13834529280 (.leaf 13501968480) (.leaf 13967553600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11639628000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15286711440 (.node 14840525700 (.node 14499650880 (.node 14433138720 (.leaf 14394339960) .empty) (.leaf 14743528800)) (.node 15143768640 (.leaf 14898723840) (.leaf 15164772480))) (.node 16179082920 (.node 16062686640 (.leaf 15674699040) (.leaf 16114418320)) (.node 16337805120 (.leaf 16195710960) (.leaf 16464782880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17546739210 (.node 16877460600 (.node 16845716160 (.leaf 16718738400) (.leaf 16860832560)) (.node 16993856880 (.leaf 16942125200) (.leaf 17381844480))) (.node 18216017820 (.node 17891771040 (.leaf 17769832080) (.leaf 18157819680)) (.node 18313014720 (.leaf 18224331840) (.leaf 18556892640))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 16591760640 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 14167090080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9523332000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 20252952720 (.node 19222014240 (.node 18889453440 (.node 18678179520 (.leaf 18662203560) .empty) (.leaf 19088989920)) (.node 19828448640 (.leaf 19554575040) (.leaf 19864965120))) (.node 20918074320 (.node 20510249760 (.leaf 20485745280) (.leaf 20796135360)) (.node 20951330400 (.leaf 20922231330) (.leaf 20978717760))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 22348085760 (.node 21623842240 (.node 21572110560 (.node 21416915520 (.leaf 21184122960) .empty) (.leaf 21591509940)) (.node 22037695680 (.leaf 21882500640) (.leaf 22128986880))) (.node 22813670880 (.node 22614134400 (.leaf 22451549120) (.leaf 22736073360)) (.node 22946695200 (.leaf 22930067160) (.leaf 23107724640))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 21145324200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 24297723450 (.node 23660189280 (.node 23533211520 (.node 23406233760 (.leaf 23279256000) .empty) (.leaf 23628444840)) (.node 24055231200 (.leaf 23744841120) (.leaf 24106962880))) (.node 24967002060 (.node 24520816320 (.leaf 24443218800) (.leaf 24934669760)) (.node 25348523200 (.leaf 24975316080) (.leaf 25374389040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27336497760 (.node 26538351840 (.node 26189163000 (.leaf 26176230080) (.leaf 26305559280)) (.node 26671376160 (.leaf 26590083520) (.leaf 27003936960))) (.node 27669058560 (.node 27469522080 (.leaf 27417790400) (.leaf 27579071520)) (.node 27896308440 (.leaf 27673215570) (.leaf 27935107200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25762376640 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 23152278240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 29564655120 (.node 28788679920 (.node 28474205760 (.node 28342494180 (.leaf 28245497280) .empty) (.leaf 28729340640)) (.node 29073204160 (.leaf 29032557840) (.leaf 29487057600))) (.node 29952642720 (.node 29879609760 (.leaf 29697679440) (.leaf 29900911040)) (.node 30220706880 (.leaf 30093729120) (.leaf 30347684640))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 31271800560 (.node 31029878880 (.node 30601640160 (.leaf 30474662400) (.leaf 30728617920)) (.node 31071680640 (.leaf 31048707690) (.leaf 31194203040))) (.node 31726300320 (.node 31659788160 (.leaf 31393739520) (.leaf 31717986300)) (.node 32125373280 (.leaf 32058861120) (.leaf 32416363980))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 30379429080 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 68208220080 (.node 33522128640 (.node 33056543520 (.node 32927214320 (.leaf 32862549720) .empty) (.leaf 33366933600)) (.node 67820232480 (.leaf 33754921200) (.leaf 67975427520))) (.node 68877498690 (.node 68441012640 (.leaf 68293985760) (.leaf 68751402720)) (.node 69100591560 (.leaf 68906597760) (.leaf 69372182880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 70691340720 (.node 70236840960 (.node 69904280160 (.leaf 69837768000) (.leaf 69992963040)) (.node 70303353120 (.leaf 70245154980) (.leaf 70569401760))) (.node 71234523360 (.node 70891460640 (.leaf 70768938240) (.leaf 70901962560)) (.node 71488478880 (.leaf 71361501120) (.leaf 71583712200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 69546777300 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 32590958400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 28001619360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18623404800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 72889937120 (.node 72083531520 (.node 72010498560 (.node 71869412160 (.leaf 71742434400) .empty) (.leaf 72062230240)) (.node 72398486160 (.leaf 72265461840) (.leaf 72476083680))) (.node 73233800640 (.node 72930583440 (.leaf 72922269420) (.leaf 73174461360)) (.node 73620647100 (.leaf 73329656400) (.leaf 73717644000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 75373057760 (.node 74545350880 (.node 74384069760 (.node 74289925710 (.leaf 74066832840) .empty) (.leaf 74493619200)) (.node 74959204320 (.leaf 74626643520) (.leaf 75291765120))) (.node 76200764640 (.node 75534338880 (.leaf 75424789440) (.leaf 75786911200)) (.node 76588752240 (.leaf 76257941760) (.leaf 76614618080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 73961521920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 78302952000 (.node 77665417830 (.node 77442324960 (.node 77028471520 (.leaf 76996139220) .empty) (.leaf 77519922480)) (.node 77907910080 (.leaf 77856178400) (.leaf 78175974240))) (.node 78683885280 (.node 78429929760 (.leaf 78334696440) (.leaf 78556907520)) (.node 79016446080 (.leaf 78855416640) (.leaf 79149470400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 80371631340 (.node 79925445600 (.node 79511592160 (.leaf 79349006880) (.leaf 79615055520)) (.node 80080640640 (.leaf 80014128480) (.leaf 80339299040))) (.node 80817817080 (.node 80546225760 (.leaf 80391030720) (.leaf 80779018320)) (.node 81011810880 (.leaf 80984423520) (.leaf 81040909950))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 79227067920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 76987825200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 82874151360 (.node 82098176160 (.node 81710188560 (.node 81477396000 (.leaf 81167005920) .empty) (.leaf 81942981120)) (.node 82408566240 (.leaf 82134692640) (.leaf 82741127040))) (.node 83339736480 (.node 83284961760 (.leaf 83073687840) (.leaf 83300937720)) (.node 83406248640 (.leaf 83365602320) (.leaf 83738809440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 84736491840 (.node 84221897760 (.node 84071370240 (.leaf 83805321600) (.leaf 84193309200)) (.node 84435230880 (.leaf 84416402070) (.leaf 84581296800))) (.node 85117425120 (.node 85021016080 (.leaf 84969284400) (.leaf 85085680680)) (.node 85371380640 (.leaf 85244402880) (.leaf 85498358400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 83747123460 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87122615580 (.node 86676429840 (.node 85900454640 (.node 85784058360 (.leaf 85767430320) .empty) (.leaf 86288442240)) (.node 86819372640 (.leaf 86715228600) (.leaf 87064417440))) (.node 87568801320 (.node 87463490400 (.leaf 87219612480) (.leaf 87530002560)) (.node 87796051200 (.leaf 87791894190) (.leaf 87995587680))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90051921960 (.node 89159550480 (.node 88461172800 (.leaf 88128612000) (.leaf 88875026240)) (.node 89824672080 (.leaf 89702733120) (.leaf 89885315520))) (.node 90498107700 (.node 90323513280 (.leaf 90090720720) (.leaf 90478708320)) (.node 90789098400 (.leaf 90530440000) (.leaf 90944293440))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 88047319360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 85625336160 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 81045066960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92058876000 (.node 91772000320 (.node 91520732160 (.node 91358146880 (.leaf 91254683520) .empty) (.leaf 91720268640)) (.node 91853292960 (.leaf 91836664920) (.leaf 91931898240))) (.node 92518414560 (.node 92312831520 (.leaf 92185853760) (.leaf 92439809280)) (.node 92599707200 (.leaf 92535042600) (.leaf 92651438880))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 93873599820 (.node 93336122880 (.node 93117024000 (.leaf 93013560640) (.leaf 93204321210)) (.node 93582609120 (.leaf 93427414080) (.leaf 93841267520))) (.node 94319785560 (.node 93892999200 (.leaf 93881913840) (.leaf 94280986800)) (.node 94668974400 (.leaf 94547035440) (.leaf 94783328640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 92850975360 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 96579813330 (.node 96243095520 (.node 95577973920 (.node 95496681280 (.leaf 95444949600) .empty) (.leaf 95910534720)) (.node 96376119840 (.leaf 96324388160) (.leaf 96575656320))) (.node 97152095040 (.node 96841704960 (.leaf 96802906200) (.leaf 96908217120)) (.node 97307290080 (.leaf 97249091940) (.leaf 97695277680))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 99127304640 (.node 98604277200 (.node 98471252880 (.leaf 98393655360) (.leaf 98587649160)) (.node 98873349120 (.leaf 98786207520) (.leaf 99000326880))) (.node 99635215680 (.node 99286026840 (.leaf 99254282400) (.leaf 99381260160)) (.node 99955305450 (.leaf 99936476640) (.leaf 100100800800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 98083265280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 95212157040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 101086745760 (.node 100632898080 (.node 100566385920 (.node 100300337280 (.leaf 100178398320) .empty) (.leaf 100624584060)) (.node 101006105200 (.leaf 100965458880) (.leaf 101031971040))) (.node 101846745000 (.node 101630580480 (.leaf 101497556160) (.leaf 101833812080)) (.node 102237014880 (.leaf 101963141280) (.leaf 102273531360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 103553890440 (.node 103204701600 (.node 102747284640 (.leaf 102661518960) (.leaf 102894311520)) (.node 103330797570 (.leaf 103326640560) (.leaf 103359896640))) (.node 104000076180 (.node 103825481760 (.leaf 103592689200) (.leaf 103980676800)) (.node 104357579040 (.leaf 104291066880) (.leaf 104446261920))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 102428726400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 105941777760 (.node 105222237120 (.node 105022700640 (.node 104860115360 (.leaf 104756652000) .empty) (.leaf 105144639600)) (.node 105687822240 (.leaf 105355261440) (.leaf 105814800000))) (.node 106463797440 (.node 106068755520 (.leaf 106037011080) (.leaf 106195733280)) (.node 106706289690 (.leaf 106515529120) (.leaf 106851785040))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 108170942880 (.node 107687099520 (.node 107375568300 (.leaf 107343236000) (.leaf 107383882320)) (.node 108073945980 (.leaf 107782955280) (.leaf 108113765760))) (.node 108946918080 (.node 108584796320 (.leaf 108520131720) (.leaf 108837368640)) (.node 109079942400 (.leaf 108998649760) (.leaf 109412503200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 106929382560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 104690139840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 100149809760 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91035584640 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 71615456640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 65 74 36781224480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (74 * (maximumGapScale / 10) : ℕ) 109412503200 =
      [0, 0, 14898723840, 14898723840, 24676011360, 24676011360, 40971490560, 40971490560, 43299416160, 43299416160, 54473459040, 54473459040, 58198140000, 81477396000, 81477396000, 85202076960, 85202076960, 121983301440, 121983301440, 140606706240, 140606706240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 74 109412503200 = 36781224480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 65 74 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 65 74 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 65 74 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 65 74 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 65 74 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 65 74 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 65 74 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 65 74 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 65 74 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 65 74 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 65 74 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 65 74 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 65 74 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 65 74 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 65 74 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 65 74 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 65 74 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 65 74 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 65 74 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 65 74 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 65 74 20 phases = true := by
  decide +kernel

theorem exactSample_65_74 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((74 : ℕ) : ℝ)/10) =
      ((36781224480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 65 74 (by decide) 36781224480 109412503200 phases ?_ phasesBound witnessGap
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
