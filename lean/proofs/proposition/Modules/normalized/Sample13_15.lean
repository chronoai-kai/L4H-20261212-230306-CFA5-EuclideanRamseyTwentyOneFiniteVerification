import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 193993800 (.node 129329200 (.node 77597520 (.leaf 0) (.leaf 105814800)) (.node 166280400 (.leaf 145495350) .empty)) (.node 332560800 (.node 290990700 (.leaf 232792560) .empty) (.node 465585120 (.leaf 387987600) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 727476750 (.node 581981400 (.node 529074000 (.leaf 517316800) (.leaf 551350800)) (.node 698377680 (.leaf 646646000) .empty)) (.node 831402000 (.node 775975200 (.leaf 740703600) .empty) (.node 905304400 (.leaf 872972100) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 498841200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1300899600 (.node 1034633600 (.node 969969000 (.leaf 952333200) (.leaf 997682400)) (.node 1280359080 (.leaf 1163962800) .empty)) (.node 1357956600 (.node 1319157840 (.leaf 1309458150) .empty) (.node 1396755360 (.leaf 1375592400) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1551950400 (.node 1474352880 (.node 1454953500 (.leaf 1437836400) .empty) (.node 1531530000 (.leaf 1496523600) .empty)) (.node 1681279600 (.node 1629547920 (.leaf 1574773200) .empty) (.node 1829084400 (.leaf 1745944200) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1422621200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 931170240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2144142000 (.node 2036934900 (.node 1995364800 (.leaf 1939938000) (.leaf 2010481200)) (.node 2133931800 (.leaf 2095133040) .empty)) (.node 2222110800 (.node 2198596400 (.leaf 2161645200) .empty) (.node 2327925600 (.leaf 2250328080) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2618916300 (.node 2494206000 (.node 2457254800 (.leaf 2433740400) .empty) (.node 2560718160 (.leaf 2521919400) .empty)) (.node 2715913200 (.node 2660486400 (.leaf 2645370000) .empty) (.node 2793510720 (.leaf 2764411650) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2405523120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3081078000 (.node 2974571600 (.node 2909907000 (.leaf 2856999600) (.leaf 2944141200)) (.node 3026303280 (.leaf 2993047200) .empty)) (.node 3159327600 (.node 3124321200 (.leaf 3103900800) .empty) (.node 3200897700 (.leaf 3181498320) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3354951600 (.node 3297894600 (.node 3280258800 (.leaf 3233230000) .empty) (.node 3346393050 (.leaf 3336693360) .empty)) (.node 3703518000 (.node 3658168800 (.leaf 3491888400) .empty) (.node 3736933200 (.leaf 3724680960) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3218014800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2826766800 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1862340480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 4009205200 (.node 3915147600 (.node 3824449200 (.leaf 3782879100) (.leaf 3879876000)) (.node 3957473520 (.leaf 3928374450) .empty)) (.node 4126777200 (.node 4112668560 (.leaf 4073869800) .empty) (.node 4157010000 (.leaf 4138534400) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 4423058640 (.node 4323290400 (.node 4306662360 (.leaf 4267863600) .empty) (.node 4397192800 (.leaf 4364860500) .empty)) (.node 4510355850 (.node 4489570800 (.leaf 4461857400) .empty) (.node 4655851200 (.leaf 4526522000) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 4190266080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4946841900 (.node 4822131600 (.node 4761666000 (.leaf 4724319600) (.leaf 4785180400)) (.node 4888643760 (.leaf 4861256400) .empty)) (.node 5043838800 (.node 4998193200 (.leaf 4973295600) .empty) (.node 5121436320 (.leaf 5092337250) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 5320972800 (.node 5199033840 (.node 5184925200 (.leaf 5154692400) .empty) (.node 5302497200 (.leaf 5237832600) .empty)) (.node 5396554800 (.node 5354228880 (.leaf 5329724400) .empty) (.node 5487253200 (.leaf 5431826400) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 5135130000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4717112400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11700889200 (.node 5608184400 (.node 5561155600 (.leaf 5528823300) (.leaf 5587021440)) (.node 5819814000 (.leaf 5625820200) .empty)) (.node 11805908400 (.node 11768957200 (.leaf 11745442800) .empty) (.node 11872420560 (.leaf 11845033200) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12118906800 (.node 12027615600 (.node 11981970000 (.leaf 11957072400) .empty) (.node 12105213120 (.leaf 12076114050) .empty)) (.node 12182810640 (.node 12168702000 (.leaf 12138469200) .empty) (.node 12255843600 (.leaf 12221609400) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 11930618700 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 12512600100 (.node 12415603200 (.node 12338005680 (.leaf 12304749600) (.leaf 12380331600)) (.node 12493200720 (.leaf 12471030000) .empty)) (.node 12609597000 (.node 12570798240 (.leaf 12544932400) .empty) (.node 12681068400 (.leaf 12658095450) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 13136151600 (.node 13036383360 (.node 13015220400 (.leaf 12969871200) .empty) (.node 13094581500 (.leaf 13062249200) .empty)) (.node 13269175920 (.node 13226850000 (.leaf 13191578400) .empty) (.node 13302432000 (.leaf 13293680400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 12803590800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 12286274000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 5509423920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3750546800 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 13625211600 (.node 13468712400 (.node 13424370960 (.leaf 13385572200) (.leaf 13438479600)) (.node 13579566000 (.leaf 13501968480) .empty)) (.node 13734761040 (.node 13676562900 (.leaf 13650109200) .empty) (.node 13801273200 (.leaf 13762148400) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 14133834000 (.node 14036022000 (.node 13899085200 (.leaf 13861738800) (.leaf 13967553600)) (.node 14113048950 (.leaf 14096882800) .empty)) (.node 14226212000 (.node 14200346160 (.leaf 14161547400) .empty) (.node 14273859600 (.leaf 14258544300) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 13838224400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 14614199600 (.node 14496627600 (.node 14466394800 (.leaf 14355541200) (.leaf 14484870400)) (.node 14549535000 (.leaf 14510736240) .empty)) (.node 14708257200 (.node 14695030350 (.leaf 14665931280) .empty) (.node 14798955600 (.leaf 14743528800) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 15131516400 (.node 14898723840 (.node 14886471600 (.leaf 14872858000) .empty) (.node 14965236000 (.leaf 14919886800) .empty)) (.node 15325510200 (.node 15286711440 (.leaf 15277011750) .empty) (.node 15405390000 (.leaf 15390174800) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 14840525700 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 14284998000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 15648833200 (.node 15542326800 (.node 15464077200 (.leaf 15441906480) (.leaf 15519504000)) (.node 15630357600 (.leaf 15597101520) .empty)) (.node 15766405200 (.node 15713497800 (.leaf 15679263600) .empty) (.node 15816200400 (.leaf 15796638000) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 16004488500 (.node 15907491600 (.node 15866650800 (.leaf 15858993150) .empty) (.node 15978034800 (.leaf 15962918400) .empty)) (.node 16129198800 (.node 16101485400 (.leaf 16062686640) .empty) (.node 16189664400 (.leaf 16166150000) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 15829894080 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 16461759600 (.node 16411875480 (.node 16373076720 (.leaf 16295479200) (.leaf 16401294000)) (.node 16440974550 (.leaf 16424808400) .empty)) (.node 16528271760 (.node 16489473000 (.leaf 16479262800) .empty) (.node 16612923600 (.leaf 16586469900) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 16993856880 (.node 16794320400 (.node 16761064320 (.leaf 16683466800) .empty) (.node 16942125200 (.leaf 16877460600) .empty)) (.node 17126881200 (.node 17071454400 (.leaf 17036182800) .empty) (.node 17185568400 (.leaf 17168451300) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 16628040000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 16217881680 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 15422507100 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 17330112800 (.node 17293161600 (.node 17247812400 (.leaf 17226649440) (.leaf 17265448200)) (.node 17322505200 (.leaf 17304246960) .empty)) (.node 17596378800 (.node 17588771200 (.leaf 17459442000) .empty) (.node 17625722400 (.leaf 17614637040) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 17847429600 (.node 17718100400 (.node 17692234560 (.leaf 17671071600) .empty) (.node 17792002800 (.leaf 17750432700) .empty)) (.node 17925027120 (.node 17895928050 (.leaf 17882701200) .empty) (.node 18041423400 (.leaf 17976758800) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 17653435800 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 18429411000 (.node 18290844000 (.node 18157819680 (.leaf 18124563600) (.leaf 18235417200)) (.node 18390612240 (.leaf 18332414100) .empty)) (.node 18494075600 (.node 18477909450 (.leaf 18457124400) .empty) (.node 18545807280 (.leaf 18517590000) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 18940849200 (.node 18789685200 (.node 18752734000 (.leaf 18729219600) .empty) (.node 18914395500 (.leaf 18856197360) .empty)) (.node 19052233200 (.node 19011392400 (.leaf 18965746800) .empty) (.node 19088989920 (.leaf 19059890850) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 18623404800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 18072054000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 19321782480 (.node 19239620400 (.node 19152478800 (.leaf 19122246000) (.leaf 19205386200)) (.node 19288526400 (.leaf 19270050800) .empty)) (.node 19399380000 (.node 19376557200 (.leaf 19364108400) .empty) (.node 19454806800 (.leaf 19438178760) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 19641872250 (.node 19554575040 (.node 19528709200 (.leaf 19496376900) .empty) (.node 19632172560 (.leaf 19593373800) .empty)) (.node 19953648000 (.node 19787367600 (.leaf 19664845200) .empty) (.node 20020160160 (.leaf 19998997200) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 19476977520 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 20286208800 (.node 20210626800 (.node 20119928400 (.leaf 20078358300) (.leaf 20175355200)) (.node 20252952720 (.leaf 20223853650) .empty)) (.node 20408147760 (.node 20369349000 (.leaf 20304684400) .empty) (.node 20452489200 (.leaf 20422256400) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 20745925200 (.node 20660339700 (.node 20645024400 (.leaf 20633886000) .empty) (.node 20718537840 (.leaf 20692672000) .empty)) (.node 20822001200 (.node 20785050000 (.leaf 20757336600) .empty) (.node 20951330400 (.leaf 20882862000) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 20563342800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 20046026000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 19102683600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 17200783600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 13320907600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 13 15 7316337600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (15 * (maximumGapScale / 10) : ℕ) 18124563600 =
      [0, 0, 1662804000, 3658168800, 4655851200, 4988412000, 5986094400, 7648898400, 7981459200, 8646580800, 10309384800, 13634992800, 14300114400, 14300114400, 21616452000, 22946695200, 24942060000, 25274620800, 26272303200, 26604864000, 29265350400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 15 18124563600 = 7316337600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 13 15 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 13 15 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 13 15 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 13 15 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 13 15 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 13 15 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 13 15 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 13 15 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 13 15 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 13 15 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 13 15 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 13 15 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 13 15 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 13 15 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 13 15 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 13 15 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 13 15 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 13 15 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 13 15 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 13 15 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 13 15 20 phases = true := by
  decide +kernel

theorem exactSample_13_15 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((15 : ℕ) : ℝ)/10) =
      ((7316337600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 13 15 (by decide) 7316337600 18124563600 phases ?_ phasesBound witnessGap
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
