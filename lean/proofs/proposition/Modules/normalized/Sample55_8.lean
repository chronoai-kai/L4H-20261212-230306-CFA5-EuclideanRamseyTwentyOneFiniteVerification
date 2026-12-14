import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 864658080 (.node 517316800 (.node 286513920 (.leaf 0) .empty) (.leaf 698377680)) (.node 1030938480 (.leaf 931170240) (.leaf 1105764660))) (.node 1363499280 (.node 1202761560 (.leaf 1197218880) (.leaf 1323241920)) (.node 1529779680 (.leaf 1396755360) (.leaf 1611640800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2764411650 (.node 2355312960 (.node 2211529320 (.leaf 2043401360) (.leaf 2273150880)) (.node 2686068000 (.leaf 2483120640) (.leaf 2715913200))) (.node 3259095840 (.node 2896974080 (.leaf 2793510720) (.leaf 3059559360)) (.node 3569485920 (.leaf 3317293980) (.leaf 3724680960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1707145440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4927442520 (.node 4655851200 (.node 4423058640 (.node 4241997760 (.leaf 4190266080) .empty) (.leaf 4589339040)) (.node 4888643760 (.leaf 4755619440) (.leaf 4921899840))) (.node 5336321760 (.node 5121436320 (.leaf 5047922880) (.leaf 5254460640)) (.node 5936210280 (.leaf 5431826400) (.leaf 5997831840))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6784240320 (.node 6451679520 (.node 6410748960 (.leaf 6207801600) (.leaf 6440594160)) (.node 6518191680 (.leaf 6489092610) (.leaf 6621655040))) (.node 7449361920 (.node 7041974940 (.leaf 6983776800) (.leaf 7294166880)) (.node 7735875840 (.leaf 7565758200) (.leaf 7914947040))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6079993920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4011194880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8810303040 (.node 8480300400 (.node 8314020000 (.node 8147739600 (.leaf 8061973920) .empty) (.leaf 8380532160)) (.node 8646580800 (.leaf 8613324720) (.leaf 8652123480))) (.node 9660891240 (.node 8846117280 (.leaf 8820251440) (.leaf 9156507360)) (.node 9886836960 (.leaf 9804674880) (.leaf 10135429920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11018847840 (.node 10346336000 (.node 10213773570 (.leaf 10176360480) (.leaf 10242872640)) (.node 10708457760 (.leaf 10508921280) (.leaf 10766655900))) (.node 11639628000 (.node 11319538230 (.leaf 11174042880) (.leaf 11460556800)) (.node 11706140160 (.leaf 11691359680) (.leaf 11786654880))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10165275120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12570798240 (.node 12371261760 (.node 12204981360 (.node 12105213120 (.leaf 12038700960) .empty) (.leaf 12338005680)) (.node 12534984000 (.leaf 12376804440) (.leaf 12544932400))) (.node 13398505120 (.node 13191578400 (.leaf 12881188320) (.leaf 13385572200)) (.node 13611517920 (.leaf 13529355840) (.leaf 13860110880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15044219190 (.node 14491336860 (.node 14071016960 (.leaf 13967553600) (.leaf 14433138720)) (.node 14800705920 (.leaf 14743528800) (.leaf 14898723840))) (.node 15597101520 (.node 15364308960 (.leaf 15185237760) (.leaf 15430821120)) (.node 15829894080 (.leaf 15763381920) (.leaf 15929662320))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13901041440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11872420560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7966678720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16916259360 (.node 16269613360 (.node 16101485400 (.node 16095942720 (.leaf 16062686640) .empty) (.leaf 16259664960)) (.node 16450674240 (.leaf 16295479200) (.leaf 16605869280))) (.node 17418360960 (.node 17123186080 (.leaf 17110253160) (.leaf 17336198880)) (.node 17625722400 (.leaf 17584791840) (.leaf 17692234560))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19155502080 (.node 18623404800 (.node 18468209760 (.leaf 18216017820) (.leaf 18525386880)) (.node 18768900150 (.leaf 18659219040) (.leaf 19088989920))) (.node 19654343280 (.node 19488062880 (.leaf 19321782480) (.leaf 19554575040)) (.node 19787367600 (.leaf 19658038400) (.leaf 19820623680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17795697920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20951330400 (.node 20427547140 (.node 20330550240 (.node 20175355200 (.leaf 19984345920) .empty) (.leaf 20369349000)) (.node 20834934120 (.leaf 20640940320) (.leaf 20847867040))) (.node 21350403360 (.node 21143041920 (.leaf 21060879840) (.leaf 21309472800)) (.node 21520378880 (.leaf 21416915520) (.leaf 21539437920))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22813670880 (.node 22348085760 (.node 22037695680 (.leaf 21940698780) (.leaf 22192890720)) (.node 22493581110 (.leaf 22383900000) (.leaf 22542079560))) (.node 23279256000 (.node 23046463440 (.leaf 22880183040) (.leaf 23212743840)) (.node 23545304640 (.leaf 23382719360) (.leaf 23550847320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21727305600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19826166360 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24867722880 (.node 24559615080 (.node 24152228100 (.node 24055231200 (.leaf 23900036160) .empty) (.leaf 24365621280)) (.node 24676011360 (.leaf 24572548000) (.leaf 24742523520))) (.node 25141596480 (.node 25034153760 (.leaf 24949884960) (.leaf 25075084320)) (.node 25264118880 (.leaf 25245059840) (.leaf 25451986560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26604864000 (.node 26108580960 (.node 25917571680 (.leaf 25762376640) (.leaf 26072766720)) (.node 26266760520 (.leaf 26218262070) (.leaf 26538351840))) (.node 54007873920 (.node 53697483840 (.leaf 26771144400) (.leaf 53949675780)) (.node 54369995680 (.leaf 54207410400) (.leaf 54473459040))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25665379740 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 55233097920 (.node 54993818880 (.node 54580901760 (.leaf 54551056560) (.leaf 54783849120)) (.node 55075980960 (.leaf 55055440440) (.leaf 55223568400))) (.node 55737190080 (.node 55559824320 (.leaf 55404629280) (.leaf 55655328960)) (.node 55903470480 (.leaf 55870214400) (.leaf 56069750880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 56980455840 (.node 56335799520 (.node 56161205100 (.leaf 56103006960) (.leaf 56236031280)) (.node 56568592080 (.leaf 56402311680) (.leaf 56749652960))) (.node 57732554880 (.node 57422164800 (.leaf 57266969760) (.leaf 57674356740)) (.node 58054883040 (.leaf 57932091360) (.leaf 58198140000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 56077141120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 54502558110 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23709026880 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15933357440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 59129310240 (.node 58780121400 (.node 58611993440 (.node 58508530080 (.leaf 58275737520) .empty) (.leaf 58718499840)) (.node 58948249360 (.leaf 58800661920) (.leaf 58957778880))) (.node 59380009920 (.node 59333003730 (.leaf 59284505280) (.leaf 59362102800)) (.node 59594895360 (.leaf 59461871040) (.leaf 59628151440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 60705136800 (.node 60060480480 (.node 59827687920 (.leaf 59801822080) (.leaf 59885886060)) (.node 60293273040 (.leaf 60126992640) (.leaf 60474333920))) (.node 61399037700 (.node 61146845760 (.leaf 60991650720) (.leaf 61324211520)) (.node 61656772320 (.leaf 61457235840) (.leaf 61779564000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 59794431840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 62853991200 (.node 62388406080 (.node 62233211040 (.node 62000418480 (.leaf 61971829920) .empty) (.leaf 62336674400)) (.node 62525342880 (.leaf 62504802360) (.leaf 62607504960))) (.node 63104690880 (.node 63057684690 (.leaf 63009186240) (.leaf 63086783760)) (.node 63319576320 (.leaf 63186552000) (.leaf 63352832400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 64716331680 (.node 63785161440 (.node 63552368880 (.leaf 63526503040) (.leaf 63610567020)) (.node 64405941600 (.leaf 64199014880) (.leaf 64429817760))) (.node 65181916800 (.node 65048892480 (.leaf 64871526720) (.leaf 65123718660)) (.node 65381453280 (.leaf 65220715560) (.leaf 65504244960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 63519112800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 61922820960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 66578672160 (.node 66113087040 (.node 65957892000 (.node 65725099440 (.leaf 65696510880) .empty) (.leaf 66061355360)) (.node 66250023840 (.leaf 66229483320) (.leaf 66332185920))) (.node 66829371840 (.node 66782365650 (.leaf 66733867200) (.leaf 66811464720)) (.node 67044257280 (.leaf 66911232960) (.leaf 67077513360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 68441012640 (.node 67509842400 (.node 67277049840 (.leaf 67251184000) (.leaf 67335247980)) (.node 67923695840 (.leaf 67903799040) (.leaf 68130622560))) (.node 68906597760 (.node 68710561920 (.leaf 68596207680) (.leaf 68773573440)) (.node 69228925920 (.leaf 68945396520) (.leaf 69372182880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 67243793760 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 70536145680 (.node 70303353120 (.node 70056866880 (.node 69954164280 (.leaf 69837768000) .empty) (.leaf 70139028960)) (.node 70469633520 (.leaf 70458548160) (.leaf 70507046610))) (.node 70802194320 (.node 70635913920 (.leaf 70554052800) (.leaf 70768938240)) (.node 70975864960 (.leaf 70968474720) (.leaf 71001730800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 72498254400 (.node 71855303520 (.node 71628480000 (.leaf 71583712200) (.leaf 71648376800)) (.node 72320888640 (.leaf 72165693600) (.leaf 72435242880))) (.node 72941668800 (.node 72670077480 (.leaf 72631278720) (.leaf 72838205440)) (.node 73096863840 (.leaf 72953606880) (.leaf 73174461360))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 71059928940 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 69449780400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 65647501920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 74278733760 (.node 74183229120 (.node 73863709920 (.node 73781547840 (.leaf 73678845240) .empty) (.leaf 74028034080)) (.node 74231727570 (.leaf 74194314480) (.leaf 74260826640))) (.node 74693155680 (.node 74493619200 (.leaf 74360594880) (.leaf 74526875280)) (.node 74784609900 (.leaf 74700545920) (.leaf 75337492230))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 76394758440 (.node 75890374560 (.node 75449293920 (.leaf 75373057760) (.leaf 75579984480)) (.node 76222935360 (.leaf 76045569600) (.leaf 76355959680))) (.node 76821544800 (.node 76666349760 (.leaf 76562886400) (.leaf 76678287840)) (.node 77287129920 (.leaf 76899142320) (.leaf 77403526200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 75353160960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 78509290860 (.node 78085275840 (.node 77918995440 (.node 77752715040 (.leaf 77670552960) .empty) (.leaf 77985507600)) (.node 78417836640 (.leaf 78218300160) (.leaf 78425226880))) (.node 79173974880 (.node 79077841920 (.leaf 79062173190) (.leaf 79097738720)) (.node 79615055520 (.leaf 79304665440) (.leaf 79770250560))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80623823280 (.node 80287567360 (.node 80080640640 (.leaf 79951311440) (.leaf 80119439400)) (.node 80402968800 (.leaf 80391030720) (.leaf 80546225760))) (.node 81395233920 (.node 81128207160 (.leaf 81011810880) (.leaf 81313071840)) (.node 81643676400 (.leaf 81477396000) (.leaf 81710188560))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 79947616320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 77588390880 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 83339736480 (.node 82786854150 (.node 82188025920 (.node 82149907840 (.leaf 81942981120) .empty) (.leaf 82233971820)) (.node 82822419680 (.leaf 82802522880) (.leaf 83029346400))) (.node 83844120360 (.node 83675992400 (.leaf 83672297280) (.leaf 83805321600)) (.node 84127649760 (.leaf 84115711680) (.leaf 84270906720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 85119914880 (.node 84736491840 (.node 84445501140 (.leaf 84387303000) (.leaf 84529565120)) (.node 84869516160 (.leaf 84852888120) (.leaf 84969284400))) (.node 85534637760 (.node 85368357360 (.leaf 85202076960) (.leaf 85434869520)) (.node 85874588800 (.leaf 85667662080) (.leaf 85912706880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 84348504240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 87601631040 (.node 86560033560 (.node 86511535110 (.leaf 86055649680) (.leaf 86527203840)) (.node 87400673360 (.leaf 87064417440) (.leaf 87568801320))) (.node 88254246080 (.node 88073185200 (.leaf 87840392640) (.leaf 88170182100)) (.node 88577569080 (.leaf 88461172800) (.leaf 88594197120))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89599269760 (.node 89093038320 (.node 88844595840 (.leaf 88760477520) (.leaf 88926757920)) (.node 89259318720 (.leaf 89159550480) (.leaf 89392343040))) (.node 90236216070 (.node 89780330640 (.leaf 89683333740) (.leaf 90013123200)) (.node 90284714520 (.leaf 90251884800) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88693965360 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85958652780 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81809956800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 73562448960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 58227239070 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 8 28400692320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 26771144400 =
      [0, 0, 28400692320, 28400692320, 30961410480, 30961410480, 50748778080, 50748778080, 58198140000, 67044257280, 67044257280, 75657582000, 75657582000, 99402423120, 99402423120, 105455029680, 105455029680, 119189790720, 119189790720, 120353753520, 120353753520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 8 26771144400 = 28400692320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 8 20 phases = true := by
  decide +kernel

theorem exactSample_55_8 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((28400692320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 8 (by decide) 28400692320 26771144400 phases ?_ phasesBound witnessGap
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
