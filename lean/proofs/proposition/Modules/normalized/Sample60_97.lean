import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1319157840 (.node 814773960 (.node 698377680 (.node 498841200 (.leaf 465585120) .empty) (.leaf 734191920)) (.node 1163962800 (.leaf 931170240) (.leaf 1248614640))) (.node 2061876960 (.node 1563035760 (.leaf 1529779680) (.leaf 1862340480)) (.node 2286844560 (.leaf 2095133040) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3026303280 (.node 2715913200 (.node 2593974240 (.leaf 2560718160) (.leaf 2687695920)) (.node 2793510720 (.leaf 2739789360) (.leaf 2918860560))) (.node 3638915280 (.node 3491888400 (.leaf 3126071520) (.leaf 3624912720)) (.node 3841077240 (.leaf 3724680960) (.leaf 4112668560))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2341619280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5121436320 (.node 4811046240 (.node 4689107280 (.leaf 4190266080) (.leaf 4692607920)) (.node 4924458000 (.leaf 4888643760) (.leaf 5103529200))) (.node 5565858480 (.node 5438880720 (.leaf 5354228880) (.leaf 5509423920)) (.node 5753301840 (.leaf 5587021440) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6983776800 (.node 6518191680 (.node 6422335920 (.leaf 6207801600) (.leaf 6477110640)) (.node 6877962000 (.leaf 6784240320) (.leaf 6906179280))) (.node 7316337600 (.node 7216569360 (.leaf 7109126640) (.leaf 7288197840)) (.node 7848434880 (.leaf 7604556960) (.leaf 7914947040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6052606560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4126777200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9311702400 (.node 8613324720 (.node 8317043280 (.leaf 8302934640) (.leaf 8380532160)) (.node 9078909840 (.leaf 8879373360) (.leaf 9293795280))) (.node 9777287520 (.node 9699690000 (.leaf 9544494960) (.leaf 9756124560)) (.node 10010080080 (.leaf 9943567920) (.leaf 10242872640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11195205840 (.node 11007762480 (.node 10708457760 (.leaf 10557827280) (.leaf 10990259280)) (.node 11096445360 (.leaf 11057646600) (.leaf 11174042880))) (.node 11639628000 (.node 11478463920 (.leaf 11406835440) (.leaf 11506603680)) (.node 12043951920 (.leaf 12038700960) (.leaf 12493200720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10503052560 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13734761040 (.node 13102895520 (.node 12803590800 (.leaf 12570798240) (.leaf 13069639440)) (.node 13501968480 (.leaf 13484061360) (.leaf 13663132560))) (.node 14045151120 (.node 13946390640 (.leaf 13889956080) (.leaf 13967553600)) (.node 14133834000 (.leaf 14083949880) (.leaf 14433138720))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15668730000 (.node 15364308960 (.node 15131516400 (.leaf 14693318640) (.leaf 15198028560)) (.node 15441906480 (.leaf 15385471920) (.leaf 15597101520))) (.node 16295479200 (.node 15847801200 (.leaf 15829894080) (.leaf 16262223120)) (.node 16761064320 (.leaf 16528271760) (.leaf 16824553200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14638543920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12507309360 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8031343320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18263634480 (.node 18032469840 (.node 17853398640 (.node 17825258880 (.leaf 17293161600) .empty) (.leaf 17925027120)) (.node 18157819680 (.leaf 18136656720) (.leaf 18235417200))) (.node 18623404800 (.node 18324100080 (.leaf 18274215960) (.leaf 18341603280)) (.node 18774035280 (.leaf 18719260560) (.leaf 19088989920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20038067280 (.node 19575738000 (.node 19395295920 (.leaf 19388294640) (.leaf 19554575040)) (.node 19787367600 (.leaf 19632172560) (.leaf 20020160160))) (.node 20718537840 (.node 20330550240 (.leaf 20252952720) (.leaf 20452489200)) (.node 21014819280 (.leaf 20951330400) (.leaf 21028927920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19321782480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22348085760 (.node 21727305600 (.node 21483427680 (.leaf 21416915520) (.leaf 21516683760)) (.node 22115293200 (.leaf 22015524960) (.leaf 22222735920))) (.node 22813670880 (.node 22453900560 (.leaf 22425683280) (.leaf 22547622240)) (.node 22909526640 (.leaf 22854751920) (.leaf 23079719520))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24228333360 (.node 23822438640 (.node 23578560720 (.leaf 23279256000) (.leaf 23744841120)) (.node 23977633680 (.leaf 23892981840) (.leaf 24210426240))) (.node 24676011360 (.node 24443218800 (.leaf 24407404560) (.leaf 24642755280)) (.node 25205085360 (.leaf 25141596480) (.leaf 25219194000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23124060960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21300519240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26538351840 (.node 25706949840 (.node 25607181600 (.leaf 25490785320) (.leaf 25692947280)) (.node 26305559280 (.leaf 25839974160) (.leaf 26413002000))) (.node 26737888320 (.node 26615949360 (.leaf 26592073200) (.leaf 26644166640)) (.node 26771144400 (.leaf 26746639920) (.leaf 26935468560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28090302240 (.node 27469522080 (.node 27236729520 (.leaf 27003936960) (.leaf 27269985600)) (.node 28012704720 (.leaf 27802082880) (.leaf 28083247920))) (.node 28597670640 (.node 28400692320 (.leaf 28167899760) (.leaf 28517088600)) (.node 28776741840 (.leaf 28633484880) (.leaf 28833021360))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26990243280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30263032800 (.node 29564655120 (.node 29487057600 (.leaf 29409460080) (.leaf 29522329200)) (.node 29897215920 (.leaf 29797447680) (.leaf 30030240240))) (.node 30883812960 (.node 30782339280 (.leaf 30728617920) (.leaf 30834432720)) (.node 31070959920 (.leaf 30961410480) (.leaf 31125734640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32524446240 (.node 31659788160 (.node 31460251680 (.leaf 31426995600) (.leaf 31543391880)) (.node 32273514000 (.leaf 31992348960) (.leaf 32358165840))) (.node 33044291280 (.node 32967007920 (.leaf 32823750960) (.leaf 33023287440)) (.node 33712595280 (.leaf 33056543520) (.leaf 33754921200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31194203040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28866277440 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25374389040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16838661840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 35384469120 (.node 34918884000 (.node 34220506320 (.node 34097983920 (.leaf 34087482000) .empty) (.leaf 34453298880)) (.node 35151676560 (.leaf 34972605360) (.leaf 35206451280))) (.node 36215871120 (.node 35850054240 (.leaf 35733657960) (.leaf 36082846800)) (.node 36548431920 (.leaf 36315639360) (.leaf 36590757840))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 74959204320 (.node 74571216720 (.node 37157274000 (.leaf 37014017040) (.leaf 37246809600)) (.node 74684085840 (.leaf 74648814240) (.leaf 74726411760))) (.node 75657582000 (.node 75191996880 (.leaf 75058972560) (.leaf 75424789440)) (.node 75944095920 (.leaf 75890374560) (.leaf 75967972080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 36714712320 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 76821544800 (.node 76287491280 (.node 76123167120 (.leaf 76045569600) (.leaf 76232716560)) (.node 76588752240 (.leaf 76355959680) (.leaf 76622008320))) (.node 77442324960 (.node 77154105600 (.leaf 77152355280) (.leaf 77435270640)) (.node 77686202880 (.leaf 77519922480) (.leaf 77752715040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 78916677840 (.node 78185044080 (.node 77985507600 (.leaf 77949693360) (.leaf 78128764560)) (.node 78218300160 (.leaf 78206047920) (.leaf 78874351920))) (.node 79615055520 (.node 79249238640 (.leaf 79149470400) (.leaf 79382262960)) (.node 80134362000 (.leaf 80080640640) (.leaf 80313433200))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 77869111320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 75996189360 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 81477396000 (.node 81011810880 (.node 80546225760 (.leaf 80422982640) (.leaf 80895414600)) (.node 81344371680 (.leaf 81244603440) (.leaf 81377627760))) (.node 81876468960 (.node 81710188560 (.leaf 81625536720) (.leaf 81752514480)) (.node 82319030640 (.leaf 82175773680) (.leaf 82408566240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 83805321600 (.node 83106943920 (.node 82940663520 (.leaf 82641358800) (.leaf 83064618000)) (.node 83439504720 (.leaf 83339736480) (.leaf 83572529040))) (.node 84503699280 (.node 84270906720 (.leaf 83921717880) (.leaf 84448924560)) (.node 85434869520 (.leaf 85202076960) (.leaf 85557391920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 82498101840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 87130929600 (.node 86133247200 (.node 85900454640 (.leaf 85667662080) (.leaf 85942780560)) (.node 86688367920 (.leaf 86598832320) (.leaf 86831624880))) (.node 87995587680 (.node 87381861840 (.leaf 87297210000) (.leaf 87663026880)) (.node 88461172800 (.leaf 88111983960) (.leaf 88584415920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 90090720720 (.node 89392343040 (.node 88873036560 (.leaf 88693965360) (.leaf 88926757920)) (.node 89758159920 (.leaf 89625135600) (.leaf 89857928160))) (.node 90822354480 (.node 90168318240 (.leaf 90133046640) (.leaf 90789098400)) (.node 91021890960 (.leaf 90878634000) (.leaf 91057705200))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 88639190640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 85567893840 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 80368207920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 92185853760 (.node 91572127920 (.node 91487476080 (.node 91321195680 (.leaf 91254683520) .empty) (.leaf 91565073600)) (.node 91853292960 (.leaf 91642671120) (.leaf 91855043280))) (.node 92665132560 (.node 92418646320 (.leaf 92385390240) (.leaf 92651438880)) (.node 92884231440 (.leaf 92719907280) (.leaf 92908735920))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 93582609120 (.node 93063302640 (.node 93011209200 (.leaf 92961828960) (.leaf 93039426480)) (.node 93242373840 (.leaf 93117024000) (.leaf 93349816560))) (.node 94280986800 (.node 93948426000 (.leaf 93815401680) (.leaf 94048194240)) (.node 94436181840 (.leaf 94323312720) (.leaf 94450290480))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 92917487520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 95762394000 (.node 95247971280 (.node 95012620560 (.leaf 94979364480) (.leaf 95212157040)) (.node 95444949600 (.leaf 95328553320) (.leaf 95677742160))) (.node 96575656320 (.node 96076815120 (.leaf 95832937200) (.leaf 96376119840)) (.node 96800623920 (.leaf 96608912400) (.leaf 96841704960))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 97639850880 (.node 97229692560 (.node 97107753600 (.leaf 97074497520) (.leaf 97201475280)) (.node 97432639920 (.leaf 97307290080) (.leaf 97540082640))) (.node 98238460320 (.node 98005667760 (.leaf 97928070240) (.leaf 98138692080)) (.node 98626447920 (.leaf 98354856600) (.leaf 98640556560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 96855398640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 94513779360 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 99635215680 (.node 99324825600 (.node 99202886640 (.leaf 98936838000) (.leaf 99206387280)) (.node 99438237360 (.leaf 99402423120) (.leaf 99617308560))) (.node 100100800800 (.node 100023203280 (.leaf 99868008240) (.leaf 100079637840)) (.node 100267081200 (.leaf 100260079920) (.leaf 100333593360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 101391741360 (.node 101031971040 (.node 100881340560 (.leaf 100721580960) (.leaf 100936115280)) (.node 101331275760 (.leaf 101298019680) (.leaf 101381159880))) (.node 101730348720 (.node 101497556160 (.leaf 101419958640) (.leaf 101622906000)) (.node 101830116960 (.leaf 101801977200) (.leaf 102362214240))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 100566385920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 103986645840 (.node 103393152720 (.node 102894311520 (.leaf 102830822640) (.leaf 103127104080)) (.node 103807574640 (.leaf 103592689200) (.leaf 103825481760))) (.node 104291066880 (.node 104213469360 (.leaf 104058274320) (.leaf 104269903920)) (.node 104523859440 (.leaf 104457347280) (.leaf 104756652000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 105920614800 (.node 105571425960 (.node 105222237120 (.leaf 105071606640) (.leaf 105521541840)) (.node 105687822240 (.leaf 105610224720) (.leaf 105708985200))) (.node 106557731280 (.node 106153407360 (.leaf 105992243280) (.leaf 106552480320)) (.node 107021088720 (.leaf 107006980080) (.leaf 107084577600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 105016831920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 102816714000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 98704045440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 91138287240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33987713760 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 60 97 31659788160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (97 * (maximumGapScale / 10) : ℕ) 84503699280 =
      [0, 20020160160, 20020160160, 32590958400, 32590958400, 64250746560, 64250746560, 76821544800, 76821544800, 101963141280, 101963141280, 109412503200, 109412503200, 113602769280, 113602769280, 117793035360, 117793035360, 130363833600, 130363833600, 138744365760, 138744365760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 97 84503699280 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 60 97 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 60 97 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 60 97 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 60 97 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 60 97 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 60 97 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 60 97 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 60 97 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 60 97 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 60 97 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 60 97 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 60 97 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 60 97 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 60 97 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 60 97 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 60 97 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 60 97 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 60 97 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 60 97 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 60 97 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 60 97 20 phases = true := by
  decide +kernel

theorem exactSample_60_97 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((97 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 60 97 (by decide) 31659788160 84503699280 phases ?_ phasesBound witnessGap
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
