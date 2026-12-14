import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1163962800 (.node 698377680 (.node 498841200 (.leaf 232792560) (.leaf 506666160)) (.node 994659120 (.leaf 785674890) (.leaf 1047566520))) (.node 1862340480 (.node 1410449040 (.leaf 1363499280) (.leaf 1629547920)) (.node 2095133040 (.leaf 1997115120) (.leaf 2153331180))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3026303280 (.node 2560718160 (.node 2327925600 (.leaf 2294669520) (.leaf 2444321880)) (.node 2677114440 (.leaf 2603044080) (.leaf 2726998560))) (.node 3259095840 (.node 3163240080 (.leaf 3159327600) (.leaf 3229996770)) (.node 3591656640 (.leaf 3491888400) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2228157360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4655851200 (.node 4306662360 (.node 4090497840 (.leaf 4084451280) (.leaf 4211429040)) (.node 4456314720 (.leaf 4423058640) (.leaf 4597653060))) (.node 4960272240 (.node 4916031120 (.leaf 4888643760) (.leaf 4955155920)) (.node 5109184080 (.leaf 5103529200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5819814000 (.node 5533300080 (.node 5354228880 (.leaf 5246786160) (.leaf 5390043120)) (.node 5692836240 (.leaf 5676557040) (.leaf 5703417720))) (.node 6285399120 (.node 5965309350 (.leaf 5963070960) (.leaf 6052606560)) (.node 6668822160 (.leaf 6518191680) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5121436320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4023985680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7449361920 (.node 7216569360 (.node 6983776800 (.leaf 6750984240) (.leaf 7041974940)) (.node 7332965640 (.leaf 7301221200) (.leaf 7428198960))) (.node 7623956340 (.node 7549130160 (.leaf 7510623120) (.leaf 7572605040)) (.node 8147739600 (.leaf 7682154480) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9325396080 (.node 8962513560 (.node 8700621930 (.leaf 8613324720) (.leaf 8909606160)) (.node 9078909840 (.leaf 9036583920) (.leaf 9278446320))) (.node 9893683800 (.node 9544494960 (.leaf 9344958480) (.leaf 9777287520)) (.node 10068278220 (.leaf 10010080080) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8413788240 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10941250320 (.node 10517991120 (.node 10359268920 (.leaf 10242872640) (.leaf 10475665200)) (.node 10622692080 (.leaf 10592061480) (.leaf 10641945600))) (.node 11174042880 (.node 11078187120 (.leaf 11074274640) (.leaf 11144943810)) (.node 11506603680 (.leaf 11406835440) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12803590800 (.node 12221609400 (.node 12005444880 (.leaf 11938932720) (.leaf 12126376080)) (.node 12512600100 (.leaf 12338005680) (.leaf 12570798240))) (.node 13024131120 (.node 12870102960 (.leaf 12830978160) (.leaf 13018476240)) (.node 13161733200 (.leaf 13036383360) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11872420560 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10209616560 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6684472080 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13880256390 (.node 13607783280 (.node 13448247120 (.leaf 13304990160) (.leaf 13591504080)) (.node 13734761040 (.leaf 13618364760) (.leaf 13878018000))) (.node 14433138720 (.node 14021274960 (.leaf 13967553600) (.leaf 14200346160)) (.node 14665931280 (.leaf 14599419120) (.leaf 14898723840))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15597101520 (.node 15343146000 (.node 15216168240 (.leaf 15131516400) (.leaf 15247912680)) (.node 15464077200 (.leaf 15364308960) (.leaf 15487552080))) (.node 16328735280 (.node 16136200080 (.leaf 16062686640) (.leaf 16324578270)) (.node 16824553200 (.leaf 16528271760) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14956921980 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17459442000 (.node 17193393360 (.node 16951530960 (.leaf 16877460600) (.leaf 16993856880)) (.node 17259905520 (.leaf 17240343120) (.leaf 17401243860))) (.node 18124563600 (.node 17925027120 (.leaf 17692234560) (.leaf 17983225260)) (.node 18432938160 (.leaf 18390612240) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 19059890850 (.node 18856197360 (.node 18556892640 (.leaf 18537639120) (.leaf 18559915920)) (.node 18993134160 (.leaf 18989221680) (.leaf 19055733840))) (.node 19896917040 (.node 19421550720 (.leaf 19321782480) (.leaf 19787367600)) (.node 20041323120 (.leaf 19920391920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 18507008520 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16827576480 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 21076680240 (.node 20485745280 (.node 20369349000 (.leaf 20252952720) (.leaf 20427547140)) (.node 20785050000 (.leaf 20718537840) (.leaf 20951330400))) (.node 21506451120 (.node 21219937200 (.leaf 21184122960) (.leaf 21363194160)) (.node 21792965040 (.leaf 21649708080) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 22813670880 (.node 22115293200 (.node 21936222000 (.leaf 21882500640) (.leaf 22079478960)) (.node 22514366160 (.leaf 22348085760) (.leaf 22580878320))) (.node 23162859720 (.node 23046463440 (.leaf 22871869020) (.leaf 23131115280)) (.node 23279256000 (.leaf 23258093040) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 21795203430 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 24443218800 (.node 24051147120 (.node 23512048560 (.leaf 23402499120) (.leaf 23977633680)) (.node 24243682320 (.leaf 24239525310) (.leaf 24310194480))) (.node 24866478000 (.node 24742523520 (.leaf 24739500240) (.leaf 24792407640)) (.node 25155290160 (.leaf 24908803920) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 51679948320 (.node 51447155760 (.node 25374389040 (.leaf 25316190900) (.leaf 25607181600)) (.node 51580180080 (.leaf 51505353900) (.leaf 51618687120))) (.node 51912740880 (.node 51796344600 (.leaf 51701111280) (.leaf 51828089040)) (.node 52378326000 (.leaf 52087335300) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 25174852560 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 23379024240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 20136556440 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13269175920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 53452753200 (.node 53164000890 (.node 52611118560 (.leaf 52460488080) (.leaf 52843911120)) (.node 53425892520 (.leaf 53309496240) (.leaf 53436474000))) (.node 54025781040 (.node 53739267120 (.leaf 53596010160) (.leaf 53882524080)) (.node 54174154320 (.leaf 54169038000) (.leaf 54213279120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 54917881200 (.node 54672995520 (.node 54473459040 (.leaf 54312294960) (.leaf 54531657180)) (.node 54730756080 (.leaf 54706251600) (.leaf 54822647880))) (.node 55171836720 (.node 55055440440 (.leaf 55044858960) (.leaf 55105324560)) (.node 55608322770 (.leaf 55537653600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 54240666480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 56653243920 (.node 56103006960 (.node 55966070160 (.leaf 55870214400) (.leaf 55969982640)) (.node 56526266160 (.leaf 56402311680) (.leaf 56568592080))) (.node 56869853040 (.node 56801384640 (.leaf 56684988360) (.leaf 56834640720)) (.node 56975979060 (.leaf 56901152880) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 58343635350 (.node 57765810960 (.node 57266969760 (.leaf 57132195120) (.leaf 57499762320)) (.node 58081743720 (.leaf 57965347440) (.leaf 58134651120))) (.node 58896517680 (.node 58622644080 (.leaf 58430932560) (.leaf 58630469040)) (.node 59362102800 (.leaf 59129310240) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 57034177200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 55637421840 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 60293273040 (.node 59743036080 (.node 59594895360 (.leaf 59495127120) (.leaf 59711291640)) (.node 60002282340 (.leaf 59827687920) (.leaf 60244264080))) (.node 60758858160 (.node 60375435120 (.leaf 60359785200) (.leaf 60526065600)) (.node 61224443280 (.leaf 61078947930) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 61940728080 (.node 61654214160 (.node 61367700240 (.leaf 61351421040) (.leaf 61510957200)) (.node 61723284480 (.leaf 61690028400) (.leaf 61797471120))) (.node 62155613520 (.node 62089101360 (.leaf 62083985040) (.leaf 62128226160)) (.node 62272009800 (.leaf 62227242000) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 61340839560 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 62959806000 (.node 62621198640 (.node 62446604220 (.leaf 62388406080) (.leaf 62587942560)) (.node 62737594920 (.leaf 62645703120) (.leaf 62832828240))) (.node 63086783760 (.node 63020271600 (.leaf 62970387480) (.leaf 63032009040)) (.node 63523269810 (.leaf 63452600640) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 64483539120 (.node 64017954000 (.node 63884929680 (.leaf 63785161440) (.leaf 63951441840)) (.node 64317258720 (.leaf 64250746560) (.leaf 64441213200))) (.node 64784800080 (.node 64599935400 (.leaf 64568190960) (.leaf 64716331680)) (.node 64890926100 (.leaf 64816099920) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 63552368880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 62370498960 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 59420300940 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 66176575920 (.node 65757772080 (.node 65414709360 (.leaf 65181916800) (.leaf 65680758000)) (.node 65996690760 (.leaf 65880294480) (.leaf 66049598160))) (.node 66545416080 (.node 66345879600 (.leaf 66258582390) (.leaf 66537591120)) (.node 67044257280 (.leaf 66811464720) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 68208220080 (.node 67626238680 (.node 67410074160 (.leaf 67335247980) (.leaf 67509842400)) (.node 67742634960 (.leaf 67657983120) (.leaf 68159211120))) (.node 68673805200 (.node 68290382160 (.leaf 68274732240) (.leaf 68441012640)) (.node 69139390320 (.leaf 68702904270) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 67277049840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 69712418160 (.node 69425904240 (.node 69255786600 (.leaf 69205902480) (.leaf 69266368080)) (.node 69604975440 (.leaf 69569161200) (.leaf 69638231520))) (.node 69998932080 (.node 69837768000 (.leaf 69779569860) (.leaf 69855675120)) (.node 70142189040 (.leaf 70070560560) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 70885334520 (.node 70502889600 (.node 70361551260 (.leaf 70303353120) (.leaf 70428702960)) (.node 70747775280 (.leaf 70536145680) (.leaf 70874753040))) (.node 71271280080 (.node 70946956080 (.leaf 70935218640) (.leaf 71001730800)) (.node 71438216850 (.leaf 71367547680) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 70285446000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 69194165040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 72483138000 (.node 71932901040 (.node 71799876720 (.leaf 71700108480) (.leaf 71866388880)) (.node 72356160240 (.leaf 72165693600) (.leaf 72398486160))) (.node 72731046960 (.node 72631278720 (.leaf 72514882440) (.leaf 72699747120)) (.node 72805873140 (.leaf 72747675000) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 74173529430 (.node 73672719120 (.node 73329656400 (.leaf 73096863840) (.leaf 73595705040)) (.node 73964545200 (.leaf 73795241520) (.leaf 74091522960))) (.node 74726411760 (.node 74452538160 (.leaf 74260826640) (.leaf 74460363120)) (.node 75191996880 (.leaf 74959204320) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 72864071280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 75890374560 (.node 75541185720 (.node 75356321040 (.leaf 75325021200) (.leaf 75424789440)) (.node 75657582000 (.leaf 75572930160) (.leaf 75699907920))) (.node 76588752240 (.node 76189679280 (.leaf 76123167120) (.leaf 76355959680)) (.node 76688520480 (.leaf 76617851310) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 77553178560 (.node 77170733640 (.node 77109112080 (.leaf 77054337360) (.leaf 77120849520)) (.node 77484108240 (.leaf 77181315120) (.leaf 77519922480))) (.node 77770622160 (.node 77694516900 (.leaf 77627365200) (.leaf 77752715040)) (.node 77985507600 (.leaf 77913879120) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 76784788080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 75250195020 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 71467315920 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 64949124240 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 52444838160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 45 17 25607181600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (17 * (maximumGapScale / 10) : ℕ) 21649708080 =
      [0, 2327925600, 2327925600, 4190266080, 4190266080, 8380532160, 8380532160, 16295479200, 16295479200, 41902660800, 41902660800, 45627341760, 45627341760, 59594895360, 59594895360, 73562448960, 73562448960, 79149470400, 79149470400, 97307290080, 97307290080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 17 21649708080 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 45 17 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 45 17 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 45 17 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 45 17 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 45 17 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 45 17 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 45 17 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 45 17 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 45 17 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 45 17 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 45 17 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 45 17 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 45 17 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 45 17 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 45 17 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 45 17 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 45 17 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 45 17 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 45 17 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 45 17 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 45 17 20 phases = true := by
  decide +kernel

theorem exactSample_45_17 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((17 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 45 17 (by decide) 25607181600 21649708080 phases ?_ phasesBound witnessGap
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
