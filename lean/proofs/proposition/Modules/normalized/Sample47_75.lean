import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 268606800 (.node 205405200 (.node 193993800 (.leaf 166280400) .empty) (.leaf 232792560)) (.node 387987600 (.leaf 290990700) (.leaf 465585120))) (.node 1018467450 (.node 931170240 (.node 905304400 (.leaf 698377680) .empty) (.leaf 952333200)) (.node 1375592400 (.leaf 1163962800) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2161645200 (.node 1899097200 (.node 1798851600 (.node 1745944200 (.leaf 1629547920) .empty) (.leaf 1810608800)) (.node 1995364800 (.leaf 1939938000) (.leaf 2036934900))) (.node 2457254800 (.node 2266664400 (.leaf 2250328080) (.leaf 2417461200)) (.node 2715913200 (.leaf 2494206000) (.leaf 2826766800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1587222000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3824449200 (.node 3362559200 (.node 3200897700 (.node 3026303280 (.leaf 2993047200) .empty) (.leaf 3297894600)) (.node 3670959600 (.leaf 3491888400) (.leaf 3802278480))) (.node 4655851200 (.node 4009205200 (.leaf 3902698800) (.leaf 4267863600)) (.node 4849845000 (.leaf 4822131600) (.leaf 4888643760))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5674318650 (.node 5354228880 (.node 5043838800 (.node 4946841900 (.leaf 4924458000) .empty) (.leaf 5121436320)) (.node 5587021440 (.leaf 5561155600) (.leaf 5653533600))) (.node 6152374800 (.node 5819814000 (.leaf 5682877200) (.leaf 6031443600)) (.node 6207801600 (.leaf 6177956400) (.leaf 6243073200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4914509600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2944141200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7129272150 (.node 6666332400 (.node 6641434800 (.node 6595789200 (.leaf 6454702800) .empty) (.leaf 6651216000)) (.node 6906179280 (.leaf 6877962000) (.leaf 7113106000))) (.node 7482618000 (.node 7371764400 (.node 7216569360 (.leaf 7150057200) .empty) (.leaf 7431454800)) (.node 7682154480 (.leaf 7657650000) (.leaf 7759752000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8665056400 (.node 8147739600 (.node 7992544560 (.node 7953745800 (.leaf 7889081200) .empty) (.leaf 8025217200)) (.node 8458129680 (.leaf 8326810800) (.leaf 8480300400))) (.node 9311702400 (.node 8923714800 (.leaf 8684953200) (.leaf 9078909840)) (.node 9441031600 (.leaf 9380170800) (.leaf 9477982800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7856748900 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10338728400 (.node 9810543600 (.node 9602693100 (.node 9580309200 (.leaf 9544494960) .empty) (.leaf 9777287520)) (.node 10217006800 (.leaf 10010080080) (.leaf 10309384800))) (.node 10833807600 (.node 10766655900 (.leaf 10475665200) (.leaf 10808226000)) (.node 10898924400 (.leaf 10863652800) (.leaf 10992982000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11785123350 (.node 11406835440 (.node 11140786800 (.node 11110554000 (.leaf 11096445360) .empty) (.leaf 11322183600)) (.node 11745442800 (.leaf 11533813200) (.leaf 11768957200))) (.node 12138469200 (.node 12087306000 (.leaf 11872420560) (.leaf 12118906800)) (.node 12338005680 (.leaf 12221609400) (.leaf 12415603200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11057646600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9505696200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6401795400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13416202800 (.node 13136151600 (.node 13062249200 (.node 12648395760 (.leaf 12609597000) .empty) (.leaf 13077464400)) (.node 13320907600 (.leaf 13240076850) (.leaf 13340804400))) (.node 14200346160 (.node 13783770000 (.node 13734761040 (.leaf 13468712400) .empty) (.leaf 13967553600)) (.node 14466394800 (.leaf 14433138720) (.leaf 14594302800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15713497800 (.node 14965236000 (.node 14798955600 (.node 14695030350 (.leaf 14665931280) .empty) (.leaf 14872858000)) (.node 15422507100 (.leaf 15286711440) (.leaf 15519504000))) (.node 15847801200 (.node 15796638000 (.leaf 15752296560) (.leaf 15816200400)) (.node 16062686640 (.leaf 15978034800) (.leaf 16166150000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14614199600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 16838661840 (.node 16743157200 (.node 16528271760 (.node 16424808400 (.leaf 16401294000) .empty) (.leaf 16612923600)) (.node 16794320400 (.leaf 16774758000) (.leaf 16824553200))) (.node 17168451300 (.node 17071454400 (.leaf 16877460600) (.leaf 17101299600)) (.node 17625722400 (.leaf 17343045720) (.leaf 17718100400))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 18554936400 (.node 18157819680 (.node 17996655600 (.node 17976758800 (.leaf 17925027120) .empty) (.leaf 18124563600)) (.node 18429411000 (.leaf 18390612240) (.leaf 18457124400))) (.node 19250154000 (.node 18856197360 (.leaf 18623404800) (.leaf 19174755600)) (.node 19350881550 (.leaf 19270050800) (.leaf 19454806800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 17792002800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16189664400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 20452489200 (.node 20046026000 (.node 19942562640 (.node 19787367600 (.leaf 19542322800) .empty) (.leaf 19981361400)) (.node 20175355200 (.leaf 20078358300) (.leaf 20252952720))) (.node 20805835050 (.node 20563342800 (.leaf 20503652400) (.leaf 20718537840)) (.node 20845515600 (.leaf 20822001200) (.leaf 21057145200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 21757150800 (.node 21533311800 (.node 21480404400 (.node 21450171600 (.leaf 21283891200) .empty) (.leaf 21494513040)) (.node 21692034000 (.leaf 21597976400) (.leaf 21727305600))) (.node 22281573600 (.node 22115293200 (.leaf 21782732400) (.leaf 22252230000)) (.node 22373951600 (.leaf 22348085760) (.leaf 22580878320))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21268774800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 23210787600 (.node 23046463440 (.node 22988265300 (.node 22891268400 (.leaf 22813670880) .empty) (.leaf 23010649200)) (.node 23112975600 (.leaf 23085262200) (.leaf 23149926800))) (.node 23925902000 (.node 23512048560 (.leaf 23279256000) (.leaf 23667243600)) (.node 24132828720 (.leaf 24110658000) (.leaf 24264147600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 25219194000 (.node 24933308400 (.node 24831206400 (.node 24734209500 (.leaf 24637212600) .empty) (.leaf 24908803920)) (.node 25108340400 (.leaf 24990966000) (.leaf 25159503600))) (.node 25461686250 (.node 25374389040 (.leaf 25300875600) (.leaf 25440901200)) (.node 25517646000 (.leaf 25477852400) (.leaf 25684779120))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 24443218800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 22780414800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 19513494000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12512600100 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 26413002000 (.node 26136255600 (.node 25995169200 (.node 25949523600 (.leaf 25939742400) .empty) (.leaf 26124498400)) (.node 26347885200 (.leaf 26189163000) (.leaf 26383156800))) (.node 27003936960 (.node 26771144400 (.node 26559514800 (.leaf 26438583600) .empty) (.leaf 26916639750)) (.node 27236729520 (.leaf 27029802800) (.leaf 27469522080))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 28323094800 (.node 27741113400 (.node 27676448800 (.node 27666500400 (.leaf 27644116500) .empty) (.leaf 27702314640)) (.node 27935107200 (.leaf 27768826800) (.leaf 28284296040))) (.node 28766509200 (.node 28581753200 (.leaf 28371593250) (.leaf 28688259600)) (.node 28919998800 (.leaf 28788679920) (.leaf 29099070000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 27547119600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 30173497200 (.node 29646817200 (.node 29564655120 (.node 29390060700 (.leaf 29293063800) .empty) (.leaf 29597911200)) (.node 30096752400 (.leaf 29875045200) (.leaf 30133703600))) (.node 30595593600 (.node 30429313200 (.leaf 30340630320) (.leaf 30554023500)) (.node 30691861200 (.leaf 30651020400) (.leaf 30792106800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 31892580720 (.node 31215366000 (.node 31059428400 (.node 31003736400 (.leaf 30961410480) .empty) (.leaf 31194203040)) (.node 31638625200 (.leaf 31426995600) (.leaf 31659788160))) (.node 32385553200 (.node 32202970800 (.leaf 32008977000) (.leaf 32299967700)) (.node 32680494000 (.leaf 32424678000) (.leaf 32978946000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 30845014200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 29228399200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 68174964000 (.node 33754921200 (.node 33422360400 (.node 33289336080 (.leaf 33256080000) .empty) (.leaf 33575850000)) (.node 67897830000 (.leaf 67599378000) (.leaf 67946328450))) (.node 69139390320 (.node 68494734000 (.node 68341244400 (.leaf 68262994800) .empty) (.leaf 68673805200)) (.node 69401281950 (.leaf 69172646400) (.leaf 69449780400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 70768938240 (.node 70225755600 (.node 70043173200 (.node 70004048400 (.leaf 69748232400) .empty) (.leaf 70128758700)) (.node 70536145680 (.leaf 70419749400) (.leaf 70578471600))) (.node 71234523360 (.node 71001730800 (.leaf 70790101200) (.leaf 71213360400)) (.node 71424990000 (.leaf 71369298000) (.leaf 71467315920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 69671487600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 72864071280 (.node 72255229200 (.node 71999413200 (.node 71874702900 (.leaf 71777706000) .empty) (.leaf 72049297320)) (.node 72553681200 (.leaf 72331974000) (.leaf 72830815200))) (.node 73640046480 (.node 73329656400 (.leaf 73135662600) (.leaf 73508727600)) (.node 73740466800 (.leaf 73662217200) (.leaf 73846973200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 74784609900 (.node 74699024400 (.node 74659899600 (.node 74493619200 (.leaf 74105631600) .empty) (.leaf 74687613000)) (.node 74752277600 (.leaf 74726411760) (.leaf 74762226000))) (.node 75398923600 (.node 74959204320 (.leaf 74881606800) (.leaf 75191996880)) (.node 75512086650 (.leaf 75424789440) (.leaf 75657582000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 74057133150 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 71583712200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 33027444450 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 76488984000 (.node 76292470800 (.node 76080841200 (.node 76015724400 (.leaf 75990142800) .empty) (.leaf 76239563400)) (.node 76433557200 (.leaf 76304228000) (.leaf 76479202800))) (.node 76950874000 (.node 76760283600 (.node 76743947280 (.leaf 76504100400) .empty) (.leaf 76911080400)) (.node 77054337360 (.leaf 76987825200) (.leaf 77127850800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 77985507600 (.node 77597520000 (.node 77486666400 (.node 77437760400 (.leaf 77320386000) .empty) (.leaf 77519922480)) (.node 77791513800 (.leaf 77694516900) (.leaf 77856178400))) (.node 78502824400 (.node 78295897680 (.leaf 78164578800) (.leaf 78318068400)) (.node 79149470400 (.leaf 78761482800) (.leaf 79315750800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 77209532400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 80147152800 (.node 79615055520 (.node 79440461100 (.node 79418077200 (.leaf 79382262960) .empty) (.leaf 79537458000)) (.node 80054774800 (.leaf 79847848080) (.leaf 80080640640))) (.node 80525062800 (.node 80176496400 (.leaf 80167937850) (.leaf 80313433200)) (.node 80671575600 (.leaf 80645994000) (.leaf 80701420800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 81159951600 (.node 80978554800 (.node 80934213360 (.node 80895414600 (.leaf 80830750000) .empty) (.leaf 80948322000)) (.node 81135054000 (.leaf 81089408400) (.leaf 81144835200))) (.node 81622891350 (.node 81399798480 (.leaf 81371581200) (.leaf 81606725200)) (.node 81865383600 (.leaf 81710188560) (.leaf 81925074000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 80736692400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 79343464200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82886403600 (.node 82447365000 (.node 82350368100 (.node 82253371200 (.leaf 82175773680) .empty) (.leaf 82382700400)) (.node 82518836400 (.leaf 82486163760) (.leaf 82641358800))) (.node 83077844850 (.node 82973919600 (.leaf 82915232400) (.leaf 82990547640)) (.node 83178572400 (.leaf 83158675600) (.leaf 83417334000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 84270906720 (.node 83999315400 (.node 83934650800 (.node 83873790000 (.leaf 83805321600) .empty) (.leaf 83971602000)) (.node 84073928400 (.leaf 84038114160) (.leaf 84096312300))) (.node 84710626000 (.node 84432070800 (.leaf 84304162800) (.leaf 84503699280)) (.node 84969284400 (.leaf 84803004000) (.leaf 85260275100))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83572529040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 86003918000 (.node 85604173200 (.node 85551265800 (.node 85357272000 (.leaf 85327426800) .empty) (.leaf 85590064560)) (.node 85815802800 (.leaf 85634406000) (.leaf 85900454640))) (.node 86366039760 (.node 86239062000 (.leaf 86027432400) (.leaf 86262576400)) (.node 86580925200 (.leaf 86450691600) (.leaf 86612526000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 87762795120 (.node 87555868400 (.node 87006219300 (.node 86909222400 (.leaf 86715228600) .empty) (.leaf 87142014960)) (.node 87629770800 (.leaf 87571083600) (.leaf 87733696050))) (.node 87995587680 (.node 87834423600 (.leaf 87814526800) (.leaf 87962331600)) (.node 88277389200 (.leaf 88228380240) (.leaf 88461172800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 86632088400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85301845200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81976237200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 75869211600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 25924626000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 75 24831206400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (75 * (maximumGapScale / 10) : ℕ) 3297894600 =
      [0, 8147739600, 32978946000, 32978946000, 35694859200, 39380741400, 40544704200, 51796344600, 59750090400, 62078016000, 70031761800, 70419749400, 72165693600, 72941668800, 81089408400, 82641358800, 87879191400, 88655166600, 89819129400, 94086993000, 106114608600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 75 3297894600 = 24831206400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 75 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 75 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 75 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 75 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 75 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 75 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 75 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 75 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 75 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 75 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 75 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 75 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 75 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 75 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 75 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 75 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 75 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 75 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 75 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 75 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 75 20 phases = true := by
  decide +kernel

theorem exactSample_47_75 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((24831206400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 75 (by decide) 24831206400 3297894600 phases ?_ phasesBound witnessGap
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
