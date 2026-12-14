import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 342342000 (.node 268606800 (.node 258658400 (.leaf 129329200) .empty) (.leaf 290990700)) (.node 465585120 (.leaf 387987600) (.leaf 498841200))) (.node 905304400 (.node 831402000 (.node 698377680 (.leaf 673873200) .empty) (.leaf 872972100)) (.node 1008767760 (.leaf 952333200) (.leaf 1300899600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2222110800 (.node 1829084400 (.node 1629547920 (.node 1587222000 (.leaf 1551950400) .empty) (.leaf 1662804000)) (.node 1939938000 (.leaf 1891439550) (.leaf 2095133040))) (.node 2618916300 (.node 2494206000 (.leaf 2238390000) (.leaf 2596532400)) (.node 2715913200 (.leaf 2670267600) (.leaf 2793510720))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1422621200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3336693360 (.node 3200897700 (.node 3026303280 (.node 3001798800 (.leaf 2909907000) .empty) (.leaf 3159327600)) (.node 3259095840 (.leaf 3233230000) (.leaf 3280258800))) (.node 3824449200 (.node 3628825200 (.leaf 3491888400) (.leaf 3750546800)) (.node 3915147600 (.leaf 3879876000) (.leaf 3957473520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5043838800 (.node 4550036400 (.node 4267863600 (.node 4219365150 (.leaf 4157010000) .empty) (.leaf 4423058640)) (.node 4822131600 (.leaf 4566315600) (.leaf 4924458000))) (.node 5282600400 (.node 5154692400 (.leaf 5121436320) (.leaf 5237832600)) (.node 5487253200 (.leaf 5354228880) (.leaf 5528823300))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3990729600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2826766800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6207801600 (.node 5819814000 (.node 5664618960 (.node 5608184400 (.leaf 5587021440) .empty) (.leaf 5697291600)) (.node 6078472400 (.leaf 5956750800) (.leaf 6152374800))) (.node 6547290750 (.node 6318655200 (.node 6285399120 (.leaf 6243073200) .empty) (.leaf 6337130800)) (.node 6750984240 (.leaf 6595789200) (.leaf 6894241200))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7682154480 (.node 7449361920 (.node 7252383600 (.node 7177770600 (.leaf 7150057200) .empty) (.leaf 7371764400)) (.node 7565758200 (.leaf 7482618000) (.leaf 7610526000))) (.node 7992544560 (.node 7914947040 (.leaf 7856748900) (.leaf 7936110000)) (.node 8147739600 (.leaf 8025217200) (.leaf 8284676400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6915308400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 9078909840 (.node 8646580800 (.node 8570998800 (.node 8535727200 (.leaf 8480300400) .empty) (.leaf 8613324720)) (.node 8875216350 (.leaf 8665056400) (.leaf 8923714800))) (.node 9580309200 (.node 9477982800 (.leaf 9243234000) (.leaf 9505696200)) (.node 9699690000 (.leaf 9629146800) (.leaf 9810543600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 10720710000 (.node 10242872640 (.node 10126476360 (.node 10010080080 (.leaf 9938451600) .empty) (.leaf 10184674500)) (.node 10475665200 (.leaf 10264035600) (.leaf 10641945600))) (.node 10898924400 (.node 10808226000 (.leaf 10734323600) (.leaf 10863652800)) (.node 10974506400 (.leaf 10941250320) (.leaf 10992982000))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9893683800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 8406398000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5561155600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 12138469200 (.node 11833621800 (.node 11571159600 (.node 11510298800 (.leaf 11406835440) .empty) (.leaf 11805908400)) (.node 11957072400 (.leaf 11908234800) (.leaf 12027615600))) (.node 12529717200 (.node 12338005680 (.node 12266377200 (.leaf 12221609400) .empty) (.leaf 12512600100)) (.node 12591961200 (.leaf 12570798240) (.leaf 12624519600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13822058250 (.node 13226850000 (.node 13136151600 (.node 13048635600 (.leaf 12969871200) .empty) (.leaf 13191578400)) (.node 13320907600 (.leaf 13269175920) (.leaf 13734761040))) (.node 14161547400 (.node 13899085200 (.leaf 13838224400) (.leaf 14133834000)) (.node 14284998000 (.leaf 14236160400) (.leaf 14355541200))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12803590800 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 15131516400 (.node 14857642800 (.node 14665931280 (.node 14594302800 (.leaf 14549535000) .empty) (.leaf 14840525700)) (.node 14919886800 (.leaf 14898723840) (.leaf 14952445200))) (.node 15519504000 (.node 15441906480 (.leaf 15297796800) (.leaf 15464077200)) (.node 15744128400 (.leaf 15648833200) (.leaf 16062686640))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 16812796000 (.node 16528271760 (.node 16461759600 (.node 16166150000 (.leaf 16149983850) .empty) (.leaf 16489473000)) (.node 16683466800 (.leaf 16612923600) (.leaf 16794320400))) (.node 16993856880 (.node 16922228400 (.leaf 16877460600) (.leaf 16942125200)) (.node 17185568400 (.leaf 17168451300) (.leaf 17226649440))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 16129198800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 14466394800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 18144126000 (.node 17792002800 (.node 17625722400 (.node 17459442000 (.leaf 17280370800) .empty) (.leaf 17769832080)) (.node 17976758800 (.leaf 17847429600) (.leaf 18072054000))) (.node 18477909450 (.node 18390612240 (.leaf 18305960400) (.leaf 18457124400)) (.node 18817398600 (.leaf 18789685200) (.leaf 18856197360))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 19554575040 (.node 19250154000 (.node 19140721600 (.node 19122246000 (.leaf 19011392400) .empty) (.leaf 19205386200)) (.node 19496376900 (.leaf 19270050800) (.leaf 19513494000))) (.node 19787367600 (.node 19608296400 (.leaf 19575738000) (.leaf 19670971320)) (.node 19966438800 (.leaf 19953648000) (.leaf 20097757680))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 18940849200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 21117610800 (.node 20718537840 (.node 20563342800 (.node 20472051600 (.leaf 20304684400) .empty) (.leaf 20633886000)) (.node 20785050000 (.leaf 20767546800) (.leaf 20805835050))) (.node 21339318000 (.node 21184122960 (.leaf 21145324200) (.leaf 21268774800)) (.node 21578079600 (.leaf 21468647200) (.leaf 21597976400))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 22406283900 (.node 22115293200 (.node 21903663600 (.node 21882500640 (.leaf 21824302500) .empty) (.leaf 21936222000)) (.node 22294364400 (.leaf 22281573600) (.leaf 22348085760))) (.node 22799977200 (.node 22503280800 (.leaf 22425683280) (.leaf 22632610000)) (.node 22961811600 (.leaf 22891268400) (.leaf 23046463440))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 21804903120 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 20175355200 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 17247812400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 11203141950 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 23758534800 (.node 23473249800 (.node 23133760650 (.node 23112975600 (.leaf 23095472400) .empty) (.leaf 23445536400)) (.node 23596700400 (.leaf 23512048560) (.leaf 23667243600))) (.node 24210426240 (.node 24132828720 (.node 24055231200 (.leaf 23925902000) .empty) (.leaf 24152228100)) (.node 24276938400 (.leaf 24264147600) (.leaf 24443218800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 49627141200 (.node 49385278800 (.node 49274425200 (.node 49119230160 (.leaf 48992252400) .empty) (.leaf 49334115600)) (.node 49584815280 (.leaf 49551559200) (.leaf 49613914350))) (.node 50205595440 (.node 49791742000 (.leaf 49662412800) (.leaf 50050400400)) (.node 50382961200 (.leaf 50341391100) (.leaf 50515985520))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 48975973200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 50981570640 (.node 50908057200 (.node 50826375600 (.node 50748778080 (.leaf 50715522000) .empty) (.leaf 50872021200)) (.node 50945756400 (.leaf 50923372500) (.leaf 50955704800))) (.node 51320178000 (.node 51214363200 (.leaf 51085034000) (.leaf 51303898800)) (.node 51546924000 (.leaf 51447155760) (.leaf 51602350800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 52378326000 (.node 51941839950 (.node 51879484800 (.node 51830578800 (.leaf 51713204400) .empty) (.leaf 51912740880)) (.node 51990338400 (.leaf 51955066800) (.leaf 52119667600))) (.node 52960307400 (.node 52710886800 (.leaf 52533521040) (.leaf 52843911120)) (.node 53043447600 (.leaf 53013214800) (.leaf 53076703680))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 51662041200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 50632381800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 53631824400 (.node 53309496240 (.node 53251298100 (.node 53235982800 (.leaf 53199946800) .empty) (.leaf 53283630400)) (.node 53542288800 (.leaf 53412959600) (.leaf 53619886320))) (.node 54041130000 (.node 53930276400 (.node 53874849600 (.leaf 53648103600) .empty) (.leaf 53989966800)) (.node 54240666480 (.leaf 54158504400) (.leaf 54269765550))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 55371373200 (.node 55038812400 (.node 54706251600 (.node 54447593200 (.leaf 54318264000) .empty) (.leaf 54900245400)) (.node 55288233000 (.leaf 55171836720) (.leaf 55341140400))) (.node 55637421840 (.node 55482226800 (.leaf 55404629280) (.leaf 55579223700)) (.node 55870214400 (.leaf 55740885200) (.leaf 55931475600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 54282992400 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 56597691150 (.node 56317892400 (.node 56202775200 (.node 55976029200 (.leaf 55959750000) .empty) (.leaf 56258202000)) (.node 56486430000 (.leaf 56369055600) (.leaf 56568592080))) (.node 56775518800 (.node 56646189600 (.leaf 56610918000) (.leaf 56676034800)) (.node 57228171000 (.leaf 57034177200) (.leaf 57366738000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 58068810800 (.node 57810152400 (.node 57699298800 (.node 57669066000 (.leaf 57616158600) .empty) (.leaf 57732554880)) (.node 57907149300 (.leaf 57848951160) (.leaf 57965347440))) (.node 58287675600 (.node 58259401200 (.leaf 58198140000) (.leaf 58275737520)) (.node 58364420400 (.leaf 58303954800) (.leaf 58530700800))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 57444987600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 55947811920 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 53154301200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 59362102800 (.node 58925616750 (.node 58814355600 (.node 58696981200 (.leaf 58645818000) .empty) (.leaf 58896517680)) (.node 59103444400 (.leaf 59003960400) (.leaf 59232773600))) (.node 59982882960 (.node 59772913200 (.node 59694663600 (.leaf 59556096600) .empty) (.leaf 59944084200)) (.node 60027224400 (.leaf 59996991600) (.leaf 60060480480))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 60914053200 (.node 60603663120 (.node 60396736400 (.node 60293273040 (.leaf 60235074900) .empty) (.leaf 60526065600)) (.node 60692346000 (.leaf 60631880400) (.leaf 60858626400))) (.node 61331886000 (.node 60973743600 (.leaf 60954894000) (.leaf 61224443280)) (.node 61544533050 (.leaf 61431370000) (.leaf 61560699200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 60138078000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62621198640 (.node 62310808560 (.node 62100838800 (.node 62022589200 (.leaf 61884022200) .empty) (.leaf 62272009800)) (.node 62388406080 (.leaf 62324917200) (.leaf 62563000500))) (.node 62959806000 (.node 62853991200 (.leaf 62724662000) (.leaf 62931588720)) (.node 63059396400 (.leaf 63020271600) (.leaf 63186552000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64211947800 (.node 63759295600 (.node 63552368880 (.node 63301669200 (.leaf 63282819600) .empty) (.leaf 63659811600)) (.node 63888624800 (.leaf 63872458650) (.leaf 64017954000))) (.node 64599935400 (.node 64428764400 (.leaf 64350514800) (.leaf 64535270800)) (.node 64652842800 (.leaf 64638734160) (.leaf 64716331680))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63241978800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 61690028400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65569904400 (.node 65287731600 (.node 65181916800 (.node 65052587600 (.leaf 64949124240) .empty) (.leaf 65259514320)) (.node 65387322000 (.leaf 65348197200) (.leaf 65514477600))) (.node 65987737200 (.node 65880294480 (.leaf 65629594800) (.leaf 65978312400)) (.node 66345879600 (.leaf 66200384250) (.leaf 66539873400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67509842400 (.node 67218851700 (.node 66966659760 (.node 66927861000 (.leaf 66863196400) .empty) (.leaf 66980768400)) (.node 67380513200 (.leaf 67277049840) (.leaf 67393446120))) (.node 68208220080 (.node 67715247600 (.leaf 67676122800) (.leaf 67897830000)) (.node 68315662800 (.leaf 68306238000) (.leaf 68528309850))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66678440400 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69837768000 (.node 69308694000 (.node 69191122000 (.node 69006366000 (.leaf 68867799000) .empty) (.leaf 69294585360)) (.node 69604975440 (.leaf 69546777300) (.leaf 69708438800))) (.node 70070560560 (.node 70004048400 (.leaf 69967097200) (.leaf 70043173200)) (.node 70225755600 (.leaf 70128758700) (.leaf 70366842000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71622510960 (.node 71001730800 (.node 70807737000 (.node 70669170000 (.leaf 70643588400) .empty) (.leaf 70856235450)) (.node 71334291600 (.leaf 71195724600) (.leaf 71359873200))) (.node 71932901040 (.node 71777706000 (.leaf 71636619600) (.leaf 71874702900)) (.node 72036364400 (.leaf 71999413200) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70536145680 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68673805200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64890926100 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 58586127600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 23085262200 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 41 5 21616452000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 17625722400 =
      [0, 2327925600, 2660486400, 6318655200, 8480300400, 10475665200, 32092117200, 32092117200, 33422360400, 40904978400, 43232904000, 46392231600, 47057353200, 51380643600, 55537653600, 69172646400, 70835450400, 73662217200, 76655264400, 88128612000, 89126294400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 5 17625722400 = 21616452000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 41 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 41 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 41 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 41 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 41 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 41 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 41 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 41 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 41 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 41 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 41 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 41 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 41 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 41 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 41 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 41 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 41 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 41 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 41 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 41 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 41 5 20 phases = true := by
  decide +kernel

theorem exactSample_41_5 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((21616452000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 41 5 (by decide) 21616452000 17625722400 phases ?_ phasesBound witnessGap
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
