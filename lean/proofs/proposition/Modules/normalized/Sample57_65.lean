import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 831402000 (.node 465585120 (.node 342342000 (.leaf 232792560) (.leaf 387987600)) (.node 665121600 (.leaf 498841200) (.leaf 698377680))) (.node 1300899600 (.node 931170240 (.leaf 872972100) (.leaf 1163962800)) (.node 1587222000 (.leaf 1309458150) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2259457200 (.node 2095133040 (.leaf 2010481200) (.leaf 2222110800)) (.node 2433740400 (.leaf 2327925600) (.leaf 2494206000))) (.node 3491888400 (.node 3026303280 (.leaf 2715913200) (.leaf 3218014800)) (.node 3957473520 (.leaf 3782879100) (.leaf 4073869800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1798851600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4822131600 (.node 4323290400 (.node 4219365150 (.leaf 4190266080) (.leaf 4267863600)) (.node 4489570800 (.leaf 4423058640) (.leaf 4655851200))) (.node 6152374800 (.node 5043838800 (.leaf 4888643760) (.leaf 5819814000)) (.node 6285399120 (.leaf 6207801600) (.leaf 6401795400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7565758200 (.node 7129272150 (.node 6692786100 (.leaf 6595789200) (.leaf 6983776800)) (.node 7431454800 (.leaf 7371764400) (.leaf 7512850800))) (.node 7815178800 (.node 7759752000 (.leaf 7724480400) (.leaf 7789597200)) (.node 7936110000 (.leaf 7914947040) (.leaf 8147739600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6484935600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4157010000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8923714800 (.node 8505882000 (.node 8380532160 (.leaf 8359369200) (.leaf 8480300400)) (.node 8729721000 (.leaf 8613324720) (.leaf 8864024400))) (.node 9311702400 (.node 9195306120 (.leaf 9106297200) (.leaf 9222166800)) (.node 9580309200 (.leaf 9544494960) (.leaf 9602693100))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10941250320 (.node 10039179150 (.node 9938451600 (.leaf 9893683800) (.leaf 10010080080)) (.node 10143104400 (.leaf 10064854800) (.leaf 10475665200))) (.node 11805908400 (.node 11251640400 (.leaf 11023412400) (.leaf 11639628000)) (.node 11972188800 (.leaf 11872420560) (.leaf 12105213120))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9699690000 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13579566000 (.node 12512600100 (.node 12338005680 (.leaf 12221609400) (.leaf 12471030000)) (.node 13269175920 (.leaf 12803590800) (.leaf 13385572200))) (.node 13861738800 (.node 13734761040 (.leaf 13650109200) (.leaf 13801273200)) (.node 14133834000 (.leaf 14073368400) (.leaf 14200346160))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15464077200 (.node 14665931280 (.node 14496627600 (.leaf 14355541200) (.leaf 14549535000)) (.node 15131516400 (.leaf 14986021050) (.leaf 15422507100))) (.node 15796638000 (.node 15630357600 (.leaf 15597101520) (.leaf 15713497800)) (.node 15953137200 (.leaf 15829894080) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14284998000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12138469200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8314020000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17792002800 (.node 16911694800 (.node 16129198800 (.leaf 16062686640) (.leaf 16295479200)) (.node 17459442000 (.leaf 16993856880) (.leaf 17638513200))) (.node 17996655600 (.node 17895928050 (.leaf 17870252400) (.leaf 17925027120)) (.node 18235417200 (.leaf 18041423400) (.leaf 18332414100))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19321782480 (.node 18828810000 (.node 18623404800 (.leaf 18390612240) (.leaf 18712940400)) (.node 19071082800 (.leaf 19011392400) (.leaf 19205386200))) (.node 19575738000 (.node 19454806800 (.leaf 19429225200) (.leaf 19554575040)) (.node 19787367600 (.leaf 19621087200) (.leaf 19998997200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18354798000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21184122960 (.node 20563342800 (.node 20369349000 (.leaf 20210626800) (.leaf 20422256400)) (.node 20805835050 (.leaf 20718537840) (.leaf 20951330400))) (.node 21649708080 (.node 21339318000 (.leaf 21242321100) (.leaf 21450171600)) (.node 22115293200 (.leaf 21727305600) (.leaf 22464482040))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23667243600 (.node 23279256000 (.node 23046463440 (.leaf 22891268400) (.leaf 23112975600)) (.node 23512048560 (.leaf 23445536400) (.leaf 23611816800))) (.node 23778097200 (.node 23744841120 (.leaf 23715742050) (.leaf 23758534800)) (.node 24152228100 (.leaf 23861237400) (.leaf 24443218800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22503280800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20145510000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25839974160 (.node 25440901200 (.node 25219194000 (.leaf 25108340400) (.leaf 25374389040)) (.node 25675650000 (.leaf 25607181600) (.leaf 25712996400))) (.node 26189163000 (.node 25995169200 (.leaf 25924626000) (.leaf 26136255600)) (.node 26559514800 (.leaf 26347885200) (.leaf 26625649050))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27469522080 (.node 27103705200 (.node 27003936960 (.leaf 26771144400) (.leaf 27062135100)) (.node 27269985600 (.leaf 27236729520) (.leaf 27436266000))) (.node 28226097900 (.node 27845571600 (.leaf 27702314640) (.leaf 28203714000)) (.node 28517088600 (.leaf 28323094800) (.leaf 28561856400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26634207600 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 59362102800 (.node 58586127600 (.node 29099070000 (.leaf 28919998800) (.leaf 58466746800)) (.node 58896517680 (.leaf 58824889200) (.leaf 59183031600))) (.node 59944084200 (.node 59798588850 (.leaf 59541174000) (.leaf 59899316400)) (.node 60257458800 (.leaf 60235074900) (.leaf 60526065600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 61457235840 (.node 61191187200 (.node 60991650720 (.leaf 60973743600) (.leaf 61024906800)) (.node 61357467600 (.leaf 61224443280) (.leaf 61399037700))) (.node 62113287600 (.node 61690028400 (.leaf 61523748000) (.leaf 61901658000)) (.node 62324917200 (.leaf 62272009800) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 60615601200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28633484880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24717092400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15962918400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 63144981900 (.node 62785522800 (.node 62621198640 (.leaf 62536546800) (.leaf 62748176400)) (.node 63020271600 (.leaf 62853991200) (.leaf 63086783760))) (.node 63744080400 (.node 63352832400 (.leaf 63241978800) (.leaf 63552368880)) (.node 64308944700 (.leaf 64017954000) (.leaf 64599935400))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 65414709360 (.node 64949124240 (.node 64745430750 (.leaf 64702638000) (.leaf 64793929200)) (.node 65181916800 (.leaf 65015636400) (.leaf 65348197200))) (.node 66345879600 (.node 65661195600 (.leaf 65569904400) (.leaf 65957892000)) (.node 66811464720 (.leaf 66733867200) (.leaf 67011001200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 64683075600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 68038916400 (.node 67655337750 (.node 67277049840 (.leaf 67218851700) (.leaf 67509842400)) (.node 67827286800 (.leaf 67742634960) (.leaf 67897830000))) (.node 68673805200 (.node 68250546000 (.leaf 68091823800) (.leaf 68462175600)) (.node 68906597760 (.leaf 68840085600) (.leaf 69006366000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 70106374800 (.node 69449780400 (.node 69338926800 (.leaf 69139390320) (.leaf 69390090000)) (.node 69837768000 (.leaf 69748232400) (.leaf 70070560560))) (.node 70464517200 (.node 70225755600 (.leaf 70128758700) (.leaf 70419749400)) (.node 70565244750 (.leaf 70536145680) (.leaf 70590920400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 69031947600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 67121854800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 72398486160 (.node 71467315920 (.node 71001730800 (.leaf 70822659600) (.leaf 71180802000)) (.node 72165693600 (.leaf 71549478000) (.leaf 72331974000))) (.node 72631278720 (.node 72508035600 (.leaf 72498254400) (.leaf 72553681200)) (.node 72747675000 (.leaf 72664534800) (.leaf 72830815200))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 73964545200 (.node 73466593200 (.node 73038665700 (.leaf 72997095600) (.leaf 73329656400)) (.node 73795241520 (.leaf 73475151750) (.leaf 73911637800))) (.node 74387804400 (.node 74176174800 (.leaf 74105631600) (.leaf 74260826640)) (.node 74659899600 (.leaf 74599434000) (.leaf 74726411760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 72864071280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 76322703600 (.node 75657582000 (.node 75191996880 (.leaf 75075600600) (.leaf 75541185720)) (.node 76123167120 (.leaf 75948572700) (.leaf 76239563400))) (.node 76488984000 (.node 76385058750 (.leaf 76355959680) (.leaf 76433557200)) (.node 76655264400 (.leaf 76588752240) (.leaf 76821544800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 78880863600 (.node 78451092720 (.node 78318068400 (.leaf 77985507600) (.leaf 78396318000)) (.node 78761482800 (.leaf 78567489000) (.leaf 78858479700))) (.node 79354875600 (.node 79149470400 (.leaf 78916677840) (.leaf 79239006000)) (.node 79597148400 (.leaf 79537458000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 77209532400 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 74811063600 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 70669170000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 80147152800 (.node 79955290800 (.node 79890174000 (.leaf 79847848080) (.leaf 79925445600)) (.node 80080640640 (.leaf 79980872400) (.leaf 80101803600))) (.node 80546225760 (.node 80479713600 (.leaf 80313433200) (.leaf 80525062800)) (.node 80671575600 (.leaf 80645994000) (.leaf 80701420800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 81477396000 (.node 81089408400 (.node 80895414600 (.leaf 80779018320) (.leaf 81029718000)) (.node 81331900650 (.leaf 81271990800) (.leaf 81387860400))) (.node 81976237200 (.node 81768386700 (.leaf 81710188560) (.leaf 81865383600)) (.node 82175773680 (.leaf 82059377400) (.leaf 82308798000))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80736692400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84193309200 (.node 83805321600 (.node 83572529040 (.leaf 83417334000) (.leaf 83639041200)) (.node 84038114160 (.leaf 83971602000) (.leaf 84137882400))) (.node 84387303000 (.node 84270906720 (.leaf 84241807650) (.leaf 84304162800)) (.node 84678293700 (.leaf 84503699280) (.leaf 84969284400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 86450691600 (.node 86027432400 (.node 85900454640 (.leaf 85551265800) (.leaf 85966966800)) (.node 86201715600 (.leaf 86133247200) (.leaf 86239062000))) (.node 87151714650 (.node 86715228600 (.leaf 86662321200) (.leaf 86873950800)) (.node 87297210000 (.leaf 87160273200) (.leaf 87530002560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 85434869520 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 82641358800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 88228380240 (.node 87962331600 (.node 87762795120 (.leaf 87629770800) (.leaf 87796051200)) (.node 88073185200 (.leaf 87995587680) (.leaf 88118830800))) (.node 88849160400 (.node 88461172800 (.leaf 88294892400) (.leaf 88810361640)) (.node 89087922000 (.leaf 89077388400) (.leaf 89159550480))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 90498107700 (.node 90061621650 (.node 89804206800 (.leaf 89625135600) (.leaf 89957696400)) (.node 90162349200 (.leaf 90090720720) (.leaf 90207117000))) (.node 90878634000 (.node 90556305840 (.leaf 90520491600) (.leaf 90789098400)) (.node 91236776400 (.leaf 91177086000) (.leaf 91287939600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 89446064400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 92376320400 (.node 91720268640 (.node 91594918800 (.leaf 91487476080) (.leaf 91620500400)) (.node 91953061200 (.leaf 91786780800) (.leaf 92164690800))) (.node 92799579600 (.node 92587950000 (.leaf 92535042600) (.leaf 92729036400)) (.node 92971528650 (.leaf 92884231440) (.leaf 93117024000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 94668974400 (.node 93815401680 (.node 93505011600 (.leaf 93408014700) (.leaf 93615865200)) (.node 94280986800 (.leaf 94007113200) (.leaf 94571977500))) (.node 95212157040 (.node 94965670800 (.leaf 94862968200) (.leaf 95056962000)) (.node 95444949600 (.leaf 95278669200) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 93349816560 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 91454220000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 87588200700 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 79731451800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 62466003600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 57 65 31426995600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (65 * (maximumGapScale / 10) : ℕ) 95444949600 =
      [0, 0, 13967553600, 13967553600, 22115293200, 22115293200, 38410772400, 38410772400, 39574735200, 39574735200, 50050400400, 50050400400, 53542288800, 73329656400, 73329656400, 76821544800, 76821544800, 108248540400, 108248540400, 125707982400, 125707982400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 65 95444949600 = 31426995600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 57 65 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 57 65 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 57 65 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 57 65 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 57 65 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 57 65 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 57 65 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 57 65 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 57 65 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 57 65 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 57 65 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 57 65 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 57 65 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 57 65 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 57 65 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 57 65 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 57 65 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 57 65 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 57 65 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 57 65 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 57 65 20 phases = true := by
  decide +kernel

theorem exactSample_57_65 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((31426995600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 57 65 (by decide) 31426995600 95444949600 phases ?_ phasesBound witnessGap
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
