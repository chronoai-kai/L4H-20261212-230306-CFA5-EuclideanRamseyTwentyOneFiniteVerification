import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 646646000 (.node 290990700 (.node 232792560 (.node 145495350 (.leaf 129329200) .empty) (.leaf 268606800)) (.node 498841200 (.leaf 387987600) (.leaf 529074000))) (.node 984891600 (.node 775975200 (.node 740703600 (.leaf 665121600) .empty) (.leaf 872972100)) (.node 1396755360 (.leaf 1293292000) (.leaf 1437836400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2250328080 (.node 1899097200 (.node 1745944200 (.node 1701176400 (.leaf 1629547920) .empty) (.leaf 1829084400)) (.node 2095133040 (.leaf 1939938000) (.leaf 2198596400))) (.node 2645370000 (.node 2560718160 (.leaf 2457254800) (.leaf 2618916300)) (.node 2715913200 (.leaf 2670267600) (.leaf 2826766800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1496523600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3824449200 (.node 3312817200 (.node 3103900800 (.node 3068629200 (.leaf 2993047200) .empty) (.leaf 3200897700)) (.node 3724680960 (.leaf 3346393050) (.leaf 3765762000))) (.node 4157010000 (.node 4029102000 (.leaf 3957473520) (.leaf 4073869800)) (.node 4267863600 (.leaf 4227022800) (.leaf 4423058640))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5121436320 (.node 4946841900 (.node 4785180400 (.node 4578253680 (.leaf 4526522000) .empty) (.leaf 4888643760)) (.node 4998193200 (.leaf 4973295600) (.leaf 5043838800))) (.node 5396554800 (.node 5184925200 (.leaf 5154692400) (.leaf 5320972800)) (.node 5487253200 (.leaf 5431826400) (.leaf 5640742800))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4489570800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2856999600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6750984240 (.node 6357027600 (.node 6152374800 (.node 6052606560 (.leaf 5819814000) .empty) (.leaf 6285399120)) (.node 6484935600 (.leaf 6401795400) (.leaf 6595789200))) (.node 7113106000 (.node 6906179280 (.node 6854447600 (.leaf 6817496400) .empty) (.leaf 7073312400)) (.node 7216569360 (.leaf 7167560400) (.leaf 7274767500))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8002244250 (.node 7648898400 (.node 7449361920 (.node 7371764400 (.leaf 7326118800) .empty) (.leaf 7512850800)) (.node 7815178800 (.leaf 7759752000) (.leaf 7968668400))) (.node 8558550000 (.node 8380532160 (.leaf 8147739600) (.leaf 8406398000)) (.node 8684953200 (.leaf 8613324720) (.leaf 8729721000))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 7301221200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9544494960 (.node 9234104880 (.node 9117708600 (.node 9078909840 (.leaf 8923714800) .empty) (.leaf 9145422000)) (.node 9441031600 (.leaf 9401238000) (.leaf 9495486000))) (.node 9699690000 (.node 9629146800 (.leaf 9602693100) (.leaf 9654044400)) (.node 9840776400 (.leaf 9777287520) (.leaf 9976824000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 11140786800 (.node 10886475600 (.node 10475665200 (.node 10330169850 (.leaf 10143104400) .empty) (.leaf 10734323600)) (.node 11012878800 (.leaf 10941250320) (.leaf 11057646600))) (.node 11473347600 (.node 11406835440 (.leaf 11251640400) (.leaf 11445634200)) (.node 11745442800 (.leaf 11729163600) (.leaf 11756024280))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 10087677600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8812861200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5674318650 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12471030000 (.node 12168702000 (.node 11957072400 (.node 11930618700 (.leaf 11872420560) .empty) (.leaf 12105213120)) (.node 12415603200 (.leaf 12304749600) (.leaf 12436023600))) (.node 13214401200 (.node 12803590800 (.node 12658095450 (.leaf 12637310400) .empty) (.leaf 13062249200)) (.node 13320907600 (.leaf 13269175920) (.leaf 13340804400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 14258544300 (.node 13801273200 (.node 13734761040 (.node 13579566000 (.leaf 13468712400) .empty) (.leaf 13773559800)) (.node 14073368400 (.leaf 14057089200) (.leaf 14200346160))) (.node 14496627600 (.node 14433138720 (.leaf 14284998000) (.leaf 14446832400)) (.node 14763949200 (.leaf 14743528800) (.leaf 14773374000))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 13385572200 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15796638000 (.node 15597101520 (.node 15390174800 (.node 15131516400 (.leaf 14965236000) .empty) (.leaf 15542326800)) (.node 15668730000 (.leaf 15648833200) (.leaf 15713497800))) (.node 16101485400 (.node 15907491600 (.leaf 15858993150) (.leaf 16062686640)) (.node 16385014800 (.leaf 16129198800) (.leaf 16401294000))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 17614637040 (.node 17101299600 (.node 16774758000 (.node 16761064320 (.leaf 16612923600) .empty) (.leaf 17071454400)) (.node 17293161600 (.leaf 17126881200) (.leaf 17459442000))) (.node 17976758800 (.node 17718100400 (.leaf 17704486800) (.leaf 17925027120)) (.node 18124563600 (.leaf 18041423400) (.leaf 18186918750))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16586469900 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14798955600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18940849200 (.node 18729219600 (.node 18457124400 (.node 18429411000 (.leaf 18390612240) .empty) (.leaf 18712940400)) (.node 18882063200 (.leaf 18789685200) (.leaf 18914395500))) (.node 19399380000 (.node 19102683600 (.leaf 19088989920) (.leaf 19321782480)) (.node 19454806800 (.leaf 19429225200) (.leaf 19528709200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 20514844350 (.node 20252952720 (.node 20032412400 (.node 19942562640 (.leaf 19787367600) .empty) (.leaf 20046026000)) (.node 20369349000 (.leaf 20335114800) (.leaf 20452489200))) (.node 20845515600 (.node 20757336600 (.leaf 20563342800) (.leaf 20785050000)) (.node 21057145200 (.leaf 21040866000) (.leaf 21117610800))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 19621087200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21856634800 (.node 21649708080 (.node 21416915520 (.node 21268774800 (.leaf 21242321100) .empty) (.leaf 21430609200)) (.node 21757150800 (.leaf 21727305600) (.leaf 21766104360))) (.node 22373951600 (.node 22115293200 (.leaf 21949012800) (.leaf 22270488240)) (.node 22580878320 (.leaf 22473435600) (.leaf 22663040400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 23537914400 (.node 23173441200 (.node 23085262200 (.node 22972950000 (.leaf 22891268400) .empty) (.leaf 23112975600)) (.node 23385070800 (.leaf 23368791600) (.leaf 23445536400))) (.node 23744841120 (.node 23596700400 (.leaf 23570246700) (.leaf 23667243600)) (.node 24055231200 (.leaf 23977633680) (.leaf 24085076400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 22842769950 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 21209988800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 18235417200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11768957200 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 25141596480 (.node 24701877200 (.node 24443218800 (.node 24288023760 (.leaf 24276938400) .empty) (.leaf 24598413840)) (.node 24908803920 (.leaf 24801361200) (.leaf 24990966000))) (.node 25413187800 (.node 25300875600 (.node 25219194000 (.leaf 25170695550) .empty) (.leaf 25316190900)) (.node 25501366800 (.leaf 25440901200) (.leaf 25712996400))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 26512486000 (.node 26223397200 (.node 25995169200 (.node 25898172300 (.leaf 25801175400) .empty) (.leaf 26072766720)) (.node 26383156800 (.leaf 26305559280) (.leaf 26413002000))) (.node 53619886320 (.node 26615949360 (.leaf 26604864000) (.leaf 26771144400)) (.node 53930276400 (.leaf 53775081360) (.leaf 54041130000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 25773462000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 54885322800 (.node 54473459040 (.node 54373690800 (.node 54240666480 (.leaf 54169038000) .empty) (.leaf 54432378000)) (.node 54583729200 (.leaf 54576922400) (.leaf 54706251600))) (.node 55171836720 (.node 55094239200 (.leaf 54997242300) (.leaf 55129510800)) (.node 55223568400 (.leaf 55205092800) (.leaf 55341140400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 55947811920 (.node 55664809200 (.node 55601607600 (.node 55537653600 (.leaf 55482226800) .empty) (.leaf 55637421840)) (.node 55740885200 (.leaf 55724719050) (.leaf 55870214400))) (.node 56452195800 (.node 56258202000 (.leaf 56103006960) (.leaf 56369055600)) (.node 56760303600 (.leaf 56701616400) (.leaf 56801384640))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 55371373200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 54124270200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 57551494000 (.node 57325167900 (.node 57213248400 (.node 57034177200 (.leaf 56911654800) .empty) (.leaf 57245806800)) (.node 57457436400 (.leaf 57422164800) (.leaf 57499762320))) (.node 57865579200 (.node 57699298800 (.node 57669066000 (.leaf 57654957360) .empty) (.leaf 57810152400)) (.node 57965347440 (.leaf 57929533200) (.leaf 57992734800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 59168109000 (.node 58696981200 (.node 58430932560 (.node 58198140000 (.leaf 58068810800) .empty) (.leaf 58586127600)) (.node 59029542000 (.leaf 58780121400) (.leaf 59129310240))) (.node 59653093500 (.node 59541174000 (.leaf 59362102800) (.leaf 59573732400)) (.node 59785362000 (.leaf 59750090400) (.leaf 59827687920))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 58052644650 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 60320660400 (.node 60138078000 (.node 59996991600 (.node 59982882960 (.leaf 59879419600) .empty) (.leaf 60027224400)) (.node 60257458800 (.leaf 60193504800) (.leaf 60293273040))) (.node 60914053200 (.node 60396736400 (.leaf 60380570250) (.leaf 60526065600)) (.node 61024906800 (.leaf 60973743600) (.leaf 61108047000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 62113287600 (.node 61806424680 (.node 61553091600 (.node 61496034600 (.leaf 61457235840) .empty) (.leaf 61690028400)) (.node 61901658000 (.leaf 61869099600) (.leaf 61981019100))) (.node 62310808560 (.node 62180118000 (.leaf 62155613520) (.leaf 62207345200)) (.node 62466003600 (.leaf 62355150000) (.leaf 62521430400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 61357467600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 59852192400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 56904848000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 63352832400 (.node 62724662000 (.node 62687710800 (.node 62648586000 (.leaf 62621198640) .empty) (.leaf 62708495850)) (.node 63241978800 (.leaf 62853991200) (.leaf 63301669200))) (.node 63823960200 (.node 63685393200 (.node 63435972600 (.leaf 63371308000) .empty) (.leaf 63785161440)) (.node 64017954000 (.leaf 63881017200) (.leaf 64229583600))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 64949124240 (.node 64638734160 (.node 64483539120 (.node 64441213200 (.leaf 64328344080) .empty) (.leaf 64535270800)) (.node 64849356000 (.leaf 64793929200) (.leaf 64913310000))) (.node 65181916800 (.node 65052587600 (.leaf 65015636400) (.leaf 65120655600)) (.node 65699233600 (.leaf 65629594800) (.leaf 65763898200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 64308944700 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 66769138800 (.node 66345879600 (.node 66151885800 (.node 66113087040 (.leaf 66013318800) .empty) (.leaf 66208942800)) (.node 66636870300 (.leaf 66557509200) (.leaf 66656269680))) (.node 67121854800 (.node 66863196400 (.leaf 66811464720) (.leaf 66966659760)) (.node 67241235600 (.leaf 67177281600) (.leaf 67277049840))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 68341244400 (.node 67957520400 (.node 67448581200 (.node 67441374000 (.leaf 67380513200) .empty) (.leaf 67509842400)) (.node 68091823800 (.leaf 68027159200) (.leaf 68237319150))) (.node 68673805200 (.node 68479811400 (.leaf 68441012640) (.leaf 68536868400)) (.node 68932463600 (.leaf 68885434800) (.leaf 68964795900))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 67343562000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 65909393550 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 69671487600 (.node 69449780400 (.node 69191122000 (.node 69139390320 (.leaf 69097064400) .empty) (.leaf 69294585360)) (.node 69569161200 (.leaf 69505207200) (.leaf 69604975440))) (.node 70389118800 (.node 69837768000 (.leaf 69769299600) (.leaf 70285446000)) (.node 70565244750 (.leaf 70419749400) (.leaf 70669170000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 71816504760 (.node 71312120880 (.node 71260389200 (.node 71213360400 (.leaf 71001730800) .empty) (.leaf 71292721500)) (.node 71519047600 (.leaf 71467315920) (.leaf 71777706000))) (.node 72165693600 (.node 71999413200 (.leaf 71932901040) (.leaf 72097225200)) (.node 72717044400 (.leaf 72613371600) (.leaf 72893170350))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 70807737000 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 74105631600 (.node 73620647100 (.node 73541286000 (.node 73329656400 (.leaf 73135662600) .empty) (.leaf 73588314800)) (.node 73795241520 (.leaf 73640046480) (.leaf 73846973200))) (.node 74493619200 (.node 74327338800 (.leaf 74260826640) (.leaf 74425150800)) (.node 75140265200 (.leaf 74941297200) (.leaf 75191996880))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 75967972080 (.node 75657582000 (.node 75445952400 (.node 75366591300 (.leaf 75325021200) .empty) (.leaf 75463588200)) (.node 75869211600 (.leaf 75851575800) (.leaf 75948572700))) (.node 76373866800 (.node 76123167120 (.leaf 75990142800) (.leaf 76174898800)) (.node 76655264400 (.leaf 76433557200) (.leaf 76821544800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 75221095950 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 72997095600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 68984195280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 62585384400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 24184560400 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 43 5 23279256000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 2327925600, 4655851200, 4655851200, 27935107200, 27935107200, 30263032800, 39574735200, 39574735200, 41902660800, 41902660800, 46558512000, 55870214400, 67509842400, 67509842400, 72165693600, 79149470400, 86133247200, 86133247200, 95444949600, 95444949600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 5 19787367600 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 43 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 43 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 43 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 43 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 43 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 43 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 43 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 43 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 43 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 43 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 43 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 43 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 43 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 43 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 43 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 43 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 43 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 43 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 43 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 43 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 43 5 20 phases = true := by
  decide +kernel

theorem exactSample_43_5 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 43 5 (by decide) 23279256000 19787367600 phases ?_ phasesBound witnessGap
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
