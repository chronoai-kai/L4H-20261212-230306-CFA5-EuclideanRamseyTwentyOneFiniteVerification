import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 731633760 (.node 387987600 (.node 253955520 (.node 232792560 (.leaf 196035840) .empty) (.leaf 258658400)) (.node 665121600 (.leaf 550236960) (.leaf 669278610))) (.node 1142799840 (.node 846518400 (.node 827706880 (.leaf 775975200) .empty) (.leaf 931170240)) (.node 1396755360 (.leaf 1163962800) (.leaf 1430011440))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1754897760 (.node 1611640800 (.node 1513151640 (.leaf 1463267520) .empty) (.leaf 1707145440)) (.node 1898154720 (.leaf 1862340480) (.leaf 2017535520))) (.node 2261413440 (.node 2194901280 (.leaf 2146864720) (.leaf 2240628390)) (.node 2638315680 (.leaf 2586584000) (.leaf 2793510720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1454953500 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3478194720 (.node 3259095840 (.node 3155632480 (.node 3026303280 (.leaf 2993047200) .empty) (.leaf 3231708480)) (.node 3396032640 (.leaf 3313870560) (.leaf 3466022560))) (.node 3724680960 (.node 3569485920 (.leaf 3530687160) (.leaf 3608284680)) (.node 3791193120 (.leaf 3753780030) (.leaf 3847203360))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4500656160 (.node 4190266080 (.node 4020962400 (.node 4011194880 (.leaf 3957473520) .empty) (.leaf 4035071040)) (.node 4345461120 (.leaf 4317243840) (.leaf 4481256780))) (.node 4604119520 (.node 4539454920 (.leaf 4522826880) (.leaf 4556082960)) (.node 4655851200 (.leaf 4613525280) (.leaf 4729364640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3867937920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2968105140 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5980978080 (.node 5483558080 (.node 5254460640 (.node 5121436320 (.leaf 5043838800) .empty) (.leaf 5320972800)) (.node 5587021440 (.leaf 5548222680) (.leaf 5742216480))) (.node 6267492000 (.node 6110804700 (.node 6085862640 (.leaf 6052606560) .empty) (.leaf 6124235040)) (.node 6518191680 (.leaf 6362996640) (.leaf 6556990440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7565758200 (.node 6983776800 (.node 6850752480 (.node 6838281450 (.leaf 6784240320) .empty) (.leaf 6932045120)) (.node 7449361920 (.leaf 7061374320) (.leaf 7501093600))) (.node 7682154480 (.node 7615642320 (.leaf 7582386240) (.leaf 7623956340)) (.node 7914947040 (.leaf 7787969280) (.leaf 7940812880))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6621655040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8690922240 (.node 8462694240 (.node 8298370080 (.node 8237275200 (.leaf 8084250720) .empty) (.leaf 8380532160)) (.node 8544856320 (.leaf 8523789120) (.leaf 8676813600))) (.node 9137107980 (.node 8973095040 (.leaf 8846117280) (.leaf 9078909840)) (.node 9195306120 (.leaf 9145422000) (.leaf 9259970720))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10398067680 (.node 9910311840 (.node 9777287520 (.node 9699690000 (.leaf 9311702400) .empty) (.leaf 9829019200)) (.node 10204073880 (.leaf 9922782870) (.leaf 10242872640))) (.node 10675201680 (.node 10636829280 (.leaf 10493572320) (.leaf 10650259620)) (.node 11174042880 (.leaf 10708457760) (.leaf 11212841640))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9262693440 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8070142080 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4909806720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11872420560 (.node 11554976160 (.node 11440091520 (.node 11435934510 (.leaf 11329237920) .empty) (.leaf 11506603680)) (.node 11717225520 (.leaf 11639628000) (.leaf 11851257600))) (.node 12221609400 (.node 12156944800 (.node 12147539040 (.leaf 12105213120) .empty) (.leaf 12204981360)) (.node 12260408160 (.leaf 12238237440) (.leaf 12415603200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12969871200 (.node 12749869440 (.node 12725993280 (.node 12606612480 (.leaf 12570798240) .empty) (.leaf 12740101920)) (.node 12893126400 (.leaf 12803590800) (.leaf 12913860960))) (.node 13230377160 (.node 13036383360 (.leaf 13007284290) (.leaf 13191578400)) (.node 13365031680 (.leaf 13295041760) (.leaf 13447193760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12443820480 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14239144920 (.node 13796022240 (.node 13768017120 (.node 13734761040 (.leaf 13611517920) .empty) (.leaf 13792959180)) (.node 14122748640 (.leaf 13967553600) (.leaf 14174480320))) (.node 14614199600 (.node 14520435930 (.leaf 14499650880) (.leaf 14566163040)) (.node 14743528800 (.leaf 14665931280) (.leaf 14862909600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15618264480 (.node 15297796800 (.node 15149423520 (.node 15053918880 (.leaf 15006166560) .empty) (.leaf 15247912680)) (.node 15364308960 (.leaf 15306110820) (.leaf 15597101520))) (.node 15985089120 (.node 15914545920 (.leaf 15752296560) (.leaf 15933357440)) (.node 16095942720 (.leaf 16029430560) (.leaf 16192015840))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14898723840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13529355840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16860832560 (.node 16761064320 (.node 16507108800 (.node 16502405920 (.leaf 16373076720) .empty) (.leaf 16528271760)) (.node 16819262460 (.leaf 16803390240) (.leaf 16827576480))) (.node 17262463680 (.node 17071454400 (.leaf 16877460600) (.leaf 17119206720)) (.node 17447189760 (.leaf 17381844480) (.leaf 17459442000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18332414100 (.node 17950892960 (.node 17625722400 (.node 17604937350 (.leaf 17559210240) .empty) (.leaf 17886228360)) (.node 18157819680 (.leaf 18002624640) (.leaf 18329351040))) (.node 18513855360 (.node 18390612240 (.leaf 18357356160) (.leaf 18431693280)) (.node 18678179520 (.leaf 18596017440) (.leaf 18830331520))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17511173680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19518760800 (.node 19321782480 (.node 19155502080 (.node 19088989920 (.leaf 18933794880) .empty) (.leaf 19232246880)) (.node 19385271360 (.leaf 19375503840) (.leaf 19399380000))) (.node 19887135840 (.node 19709770080 (.leaf 19681552800) (.leaf 19864965120)) (.node 19920391920 (.leaf 19903763880) (.leaf 19961962020))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20689438770 (.node 20408147760 (.node 20252952720 (.node 20020160160 (.leaf 19977834240) .empty) (.leaf 20274115680)) (.node 20570397120 (.leaf 20485745280) (.leaf 20685281760))) (.node 20912531640 (.node 20834934120 (.leaf 20796135360) (.leaf 20847867040)) (.node 21184122960 (.leaf 20951330400) (.leaf 21287586320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19968428480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18894996120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16210827360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11277506240 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 22202590410 (.node 21727305600 (.node 21488544000 (.node 21475113660 (.leaf 21450171600) .empty) (.leaf 21631800960)) (.node 21882500640 (.leaf 21775057920) (.leaf 21980518560))) (.node 22606744160 (.node 22348085760 (.node 22296354080 (.leaf 22215061440) .empty) (.leaf 22425683280)) (.node 22862679840 (.leaf 22813670880) (.leaf 22865402560))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 23662679040 (.node 23279256000 (.node 23013207360 (.node 22988265300 (.leaf 22979951280) .empty) (.leaf 23046463440)) (.node 23498354880 (.leaf 23448559680) (.leaf 23580516960))) (.node 23888098080 (.node 23773940190 (.leaf 23744841120) (.leaf 23811353280)) (.node 24055231200 (.leaf 24041122560) (.leaf 24184560400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 22930067160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 25063998960 (.node 24559615080 (.node 24509730960 (.node 24501416940 (.leaf 24337404000) .empty) (.leaf 24542987040)) (.node 24633685440 (.leaf 24624279680) (.leaf 24676011360))) (.node 25341132960 (.node 25274620800 (.leaf 25141596480) (.leaf 25287091830)) (.node 25568382840 (.leaf 25503718240) (.leaf 25607181600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 26538351840 (.node 26072766720 (.node 26014568580 (.node 26001138240 (.leaf 25857881280) .empty) (.leaf 26039510640)) (.node 26383156800 (.leaf 26144395200) (.leaf 26513847360))) (.node 26870912640 (.node 26641815200 (.leaf 26577150600) (.leaf 26804400480)) (.node 27081534480 (.leaf 27003936960) (.leaf 27215566560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 25762376640 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 24210426240 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 28090302240 (.node 27602546400 (.node 27521253760 (.node 27511848000 (.leaf 27469522080) .empty) (.leaf 27585918360)) (.node 27808129440 (.leaf 27644116500) (.leaf 27935107200))) (.node 28371593250 (.node 28257435360 (.node 28114178400 (.leaf 28104410880) .empty) (.leaf 28334180160)) (.node 28555887360 (.leaf 28400692320) (.leaf 28565016480))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 29165582160 (.node 28969740800 (.node 28811502720 (.node 28729340640 (.leaf 28647178560) .empty) (.leaf 28866277440)) (.node 29132326080 (.leaf 29099070000) (.leaf 29157268140))) (.node 29538789280 (.node 29448258840 (.leaf 29331862560) (.leaf 29487057600)) (.node 29863959840 (.leaf 29797447680) (.leaf 29930472000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 28594686120 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 30695361840 (.node 30513732480 (.node 30370475520 (.node 30263032800 (.leaf 30107837760) .empty) (.leaf 30418227840)) (.node 30662105760 (.leaf 30612221640) (.leaf 30670419780))) (.node 31047176160 (.node 30857947120 (.leaf 30728617920) (.leaf 30961410480)) (.node 31278854880 (.leaf 31194203040) (.leaf 31297666400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 31929337440 (.node 31737385680 (.node 31460251680 (.node 31456094670 (.leaf 31393739520) .empty) (.leaf 31575136320)) (.node 31871417760 (.leaf 31866714880) (.leaf 31892580720))) (.node 32183571420 (.node 32167699200 (.leaf 32125373280) (.leaf 32177104960)) (.node 32225141520 (.leaf 32191885440) (.leaf 32241769560))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 31349398080 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 30030240240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 27396008640 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 32990031360 (.node 32746153440 (.node 32483515680 (.node 32463980640 (.leaf 32435763360) .empty) (.leaf 32626772640)) (.node 32823750960 (.leaf 32770029600) (.leaf 32969246310))) (.node 33631678080 (.node 33250537320 (.node 33211738560 (.leaf 33056543520) .empty) (.leaf 33315201920)) (.node 33754921200 (.leaf 33713840160) (.leaf 67552168320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 68154498720 (.node 67820232480 (.node 67626238680 (.node 67609610640 (.leaf 67576354560) .empty) (.leaf 67665037440)) (.node 68011241760 (.leaf 67867984800) (.leaf 68130622560))) (.node 68353715430 (.node 68208220080 (.leaf 68195967840) (.leaf 68307988320)) (.node 68441012640 (.leaf 68374500480) (.leaf 68635006440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 67568040540 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 69579109600 (.node 69139390320 (.node 69098309280 (.node 69081192180 (.leaf 68751402720) .empty) (.leaf 69106134240)) (.node 69262633440 (.leaf 69180471360) (.leaf 69344795520))) (.node 69904280160 (.node 69682572960 (.leaf 69643774200) (.leaf 69837768000)) (.node 70124281920 (.leaf 70070560560) (.leaf 70148158080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70768938240 (.node 70669170000 (.node 70613743200 (.node 70458548160 (.leaf 70430330880) .empty) (.leaf 70652541960)) (.node 70717206560 (.leaf 70710740100) (.leaf 70726612320))) (.node 71319175200 (.node 71022893760 (.leaf 71001730800) (.leaf 71156925840)) (.node 71438216850 (.leaf 71434059840) (.leaf 71544913440))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 70267538880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 68699671040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 72223891740 (.node 71932901040 (.node 71700108480 (.node 71661309720 (.leaf 71615456640) .empty) (.leaf 71847135360)) (.node 72165693600 (.leaf 72036364400) (.leaf 72198949680))) (.node 72476083680 (.node 72237322080 (.leaf 72232205760) (.leaf 72380579040)) (.node 72523836000 (.leaf 72514882440) (.leaf 72631278720))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 73614180640 (.node 73174461360 (.node 73030351680 (.node 72963839520 (.leaf 72864071280) .empty) (.leaf 73096863840)) (.node 73407253920 (.leaf 73355522240) (.leaf 73562448960))) (.node 73761985440 (.node 73728729360 (.leaf 73678845240) (.leaf 73737043380)) (.node 73924570720 (.leaf 73795241520) (.leaf 74028034080))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 72729296640 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 74780133120 (.node 74493619200 (.node 74329295040 (.node 74247132960 (.leaf 74197337760) .empty) (.leaf 74411457120)) (.node 74560131360 (.leaf 74522718270) (.leaf 74636876160))) (.node 74959204320 (.node 74804009280 (.leaf 74789900640) (.leaf 74933338480)) (.node 75250195020 (.leaf 75086182080) (.leaf 75258509040))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 76089911040 (.node 75812777040 (.node 75382463520 (.node 75373057760 (.leaf 75308393160) .empty) (.leaf 75424789440)) (.node 76023398880 (.leaf 75890374560) (.leaf 76035869910))) (.node 76380464160 (.node 76317160920 (.leaf 76252496320) (.leaf 76355959680)) (.node 76749916320 (.leaf 76511154720) (.leaf 76821544800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 75291765120 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74164970880 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 71596645120 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 32280568320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 21416915520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 76 20640940320) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (76 * (maximumGapScale / 10) : ℕ) 4035071040 =
      [0, 931170240, 6983776800, 7294166880, 7294166880, 27935107200, 41281880640, 45316951680, 52145533440, 52300728480, 54318264000, 54318264000, 57422164800, 58353335040, 64405941600, 72476083680, 74028034080, 77597520000, 81011810880, 82563761280, 85357272000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 76 4035071040 = 20640940320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 76 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 76 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 76 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 76 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 76 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 76 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 76 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 76 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 76 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 76 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 76 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 76 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 76 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 76 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 76 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 76 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 76 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 76 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 76 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 76 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 76 20 phases = true := by
  decide +kernel

theorem exactSample_37_76 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((20640940320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 76 (by decide) 20640940320 4035071040 phases ?_ phasesBound witnessGap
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
