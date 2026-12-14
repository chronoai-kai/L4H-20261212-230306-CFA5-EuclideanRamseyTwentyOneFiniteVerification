import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 491450960 (.node 232792560 (.node 63488880 (.leaf 0) (.leaf 166280400)) (.node 387987600 (.leaf 275118480) (.leaf 465585120))) (.node 931170240 (.node 598609440 (.leaf 594914320) (.leaf 864658080)) (.node 1016935920 (.leaf 984891600) (.leaf 1030938480))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1563035760 (.node 1273512240 (.node 1189828640 (.leaf 1128148560) (.leaf 1241560320)) (.node 1460244240 (.leaf 1396755360) (.leaf 1465223760))) (.node 1862340480 (.node 1671873840 (.leaf 1629547920) (.leaf 1784742960)) (.node 1991669680 (.leaf 1888206320) (.leaf 1995364800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1086365280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2638315680 (.node 2427693840 (.node 2405523120 (.leaf 2381646960) (.leaf 2413691280)) (.node 2524903920 (.leaf 2483120640) (.leaf 2586584000))) (.node 2959791120 (.node 2856999600 (.leaf 2793510720) (.leaf 2861979120)) (.node 3068629200 (.leaf 3026303280) (.leaf 3126071520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3921659280 (.node 3724680960 (.node 3284961680 (.leaf 3259095840) (.leaf 3392120160)) (.node 3824449200 (.leaf 3802278480) (.leaf 3879876000))) (.node 4190266080 (.node 4035071040 (.leaf 3983339360) (.leaf 4064916240)) (.node 4258734480 (.leaf 4253754960) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3181498320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2327925600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4937652720 (.node 4578253680 (.node 4465384560 (.leaf 4423058640) (.leaf 4522826880)) (.node 4681717040 (.leaf 4655851200) (.leaf 4788875520))) (.node 5276631360 (.node 5199033840 (.leaf 5121436320) (.leaf 5221204560)) (.node 5328363040 (.leaf 5318414640) (.leaf 5354228880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5862139920 (.node 5655489840 (.node 5587021440 (.leaf 5461671600) (.leaf 5650510320)) (.node 5819814000 (.leaf 5753301840) (.leaf 5847201360))) (.node 6078472400 (.node 5975009040 (.leaf 5919582240) (.leaf 6052606560)) (.node 6334408080 (.leaf 6185630880) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5431826400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6835636080 (.node 6715170000 (.node 6617959920 (.leaf 6595789200) (.leaf 6673386720)) (.node 6750984240 (.leaf 6725118400) (.leaf 6828581760))) (.node 7216569360 (.node 6983776800 (.leaf 6858426960) (.leaf 7047265680)) (.node 7316337600 (.leaf 7243956720) (.leaf 7371764400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8147739600 (.node 8014715280 (.node 7914947040 (.leaf 7475227760) (.leaf 7992544560)) (.node 8111925360 (.leaf 8070142080) (.leaf 8121873760))) (.node 8380532160 (.node 8232391440 (.leaf 8225337120) (.leaf 8255182320)) (.node 8447044320 (.leaf 8444021040) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7449361920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6518191680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4356546480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9311702400 (.node 8846117280 (.node 8713092960 (.leaf 8640712080) (.leaf 8768519760)) (.node 8871983120 (.leaf 8858369520) (.leaf 8879373360))) (.node 9544494960 (.node 9411470640 (.leaf 9389299920) (.leaf 9466897440)) (.node 9651937680 (.leaf 9629146800) (.leaf 9777287520))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10242872640 (.node 10037467440 (.node 9843799680 (.leaf 9840776400) (.leaf 10010080080)) (.node 10165275120 (.leaf 10109848320) (.leaf 10229178960))) (.node 10708457760 (.node 10268738480 (.leaf 10255124880) (.leaf 10276128720)) (.node 10863652800 (.leaf 10808226000) (.leaf 10941250320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9795194640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11484432960 (.node 11237531760 (.node 11174042880 (.leaf 11048693040) (.leaf 11191950000)) (.node 11406835440 (.leaf 11240555040) (.leaf 11458567120))) (.node 11639628000 (.node 11562030480 (.leaf 11506603680) (.leaf 11625934320)) (.node 12105213120 (.leaf 11672884080) (.leaf 12204981360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12779086320 (.node 12570798240 (.node 12422657520 (.leaf 12338005680) (.leaf 12445448400)) (.node 12634287120 (.leaf 12588705360) (.leaf 12637310400))) (.node 13022689680 (.node 12881188320 (.leaf 12855322480) (.leaf 12958785840)) (.node 13069639440 (.leaf 13036383360) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12260408160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11025902160 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13842203760 (.node 13657163520 (.node 13605431840 (.leaf 13601736720) (.leaf 13607783280)) (.node 13768017120 (.leaf 13734761040) (.leaf 13819412880))) (.node 14175841680 (.node 13985460720 (.leaf 13967553600) (.leaf 14034065760)) (.node 14277943680 (.leaf 14252077840) (.leaf 14355541200))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15053918880 (.node 14898723840 (.node 14466394800 (.leaf 14433138720) (.leaf 14611156560)) (.node 15002187200 (.leaf 14998492080) (.leaf 15004538640))) (.node 15364308960 (.node 15164772480 (.leaf 15131516400) (.leaf 15216168240)) (.node 15430821120 (.leaf 15382216080) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14419445040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16395247440 (.node 15829894080 (.node 15674699040 (.leaf 15648833200) (.leaf 15752296560)) (.node 16007911920 (.leaf 15863150160) (.leaf 16295479200))) (.node 16528271760 (.node 16401294000 (.leaf 16398942560) (.leaf 16450674240)) (.node 16612923600 (.leaf 16561527840) (.leaf 16699803120))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17259905520 (.node 17045588560 (.node 16827576480 (.leaf 16778971440) (.leaf 16922228400)) (.node 17149051920 (.leaf 17071454400) (.leaf 17226649440))) (.node 17743966240 (.node 17404667280 (.leaf 17304246960) (.leaf 17692234560)) (.node 17847429600 (.leaf 17798049360) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16761064320 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15525473040 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13501968480 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8613324720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 18468209760 (.node 18157819680 (.node 18009678960 (.leaf 17958283200) (.leaf 18096558480)) (.node 18318983760 (.leaf 18175726800) (.leaf 18442343920))) (.node 18701002320 (.node 18623404800 (.leaf 18545807280) (.leaf 18656660880)) (.node 18993134160 (.leaf 18801422640) (.leaf 19088989920))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19572482160 (.node 19355038560 (.node 19244184960 (.leaf 19194804720) (.leaf 19321782480)) (.node 19521318960 (.leaf 19406434320) (.leaf 19554575040))) (.node 19864965120 (.node 19735635920 (.leaf 19715739120) (.leaf 19839099280)) (.node 20020160160 (.leaf 19942562640) (.leaf 20053416240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 19140721600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 20640940320 (.node 20485745280 (.node 20379930480 (.leaf 20252952720) (.leaf 20389889520)) (.node 20591560080 (.leaf 20537476960) (.leaf 20620519920))) (.node 20951330400 (.node 20751793920 (.leaf 20718537840) (.leaf 20918074320)) (.node 21132391280 (.leaf 21112494480) (.leaf 21235854640))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 21786644880 (.node 21450171600 (.node 21339318000 (.leaf 21261720480) (.leaf 21416915520)) (.node 21649708080 (.leaf 21494513040) (.leaf 21776685840))) (.node 22115293200 (.node 21988315440 (.leaf 21882500640) (.leaf 22017275280)) (.node 22270488240 (.leaf 22148549280) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 21255751440 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 20097757680 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 22813670880 (.node 22632610000 (.node 22509249840 (.leaf 22348085760) (.leaf 22529146640)) (.node 22658475840 (.leaf 22652506800) (.leaf 22736073360))) (.node 23173441200 (.node 22891268400 (.leaf 22846926960) (.leaf 23046463440)) (.node 23279256000 (.leaf 23183400240) (.leaf 46681755120))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47356657920 (.node 47024097120 (.node 46924328880 (.leaf 46827118800) (.leaf 46970375760)) (.node 47101694640 (.leaf 47090609280) (.leaf 47256889680))) (.node 47489682240 (.node 47463816400 (.leaf 47360353040) (.leaf 47468519280)) (.node 47680148880 (.leaf 47567279760) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46713707040 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 48367131120 (.node 48078510480 (.node 47955267360 (.leaf 47788986960) (.leaf 48065537520)) (.node 48223874160 (.leaf 48110462400) (.leaf 48321084240))) (.node 48653645040 (.node 48487364640 (.leaf 48420852480) (.leaf 48498450000)) (.node 48753413280 (.leaf 48731242560) (.leaf 48757108400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 49475265840 (.node 49119230160 (.node 48886437600 (.leaf 48865274640) (.leaf 49076904240)) (.node 49352022720 (.leaf 49185742320) (.leaf 49462292880))) (.node 49817607840 (.node 49666977360 (.leaf 49507217760) (.leaf 49763886480)) (.node 49895205360 (.leaf 49884120000) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 48860571760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 47722474800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 22314829680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 50515985520 (.node 50257327120 (.node 50127997920 (.leaf 50050400400) (.leaf 50153863760)) (.node 50283192960 (.leaf 50262030000) (.leaf 50473659600))) (.node 50903973120 (.node 50748778080 (.leaf 50582497680) (.leaf 50852241440)) (.node 51063732720 (.leaf 51014826720) (.leaf 51160641840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 51658785360 (.node 51447155760 (.node 51291960720 (.leaf 51280875360) (.leaf 51303898800)) (.node 51550619120 (.leaf 51524753280) (.leaf 51654082480))) (.node 51979253040 (.node 51870414960 (.leaf 51679948320) (.leaf 51912740880)) (.node 52067935920 (.leaf 51986254320) (.leaf 52145533440))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 51214363200 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 52700654160 (.node 52557397200 (.node 52411582080 (.leaf 52300728480) (.leaf 52460488080)) (.node 52677630720 (.leaf 52611118560) (.leaf 52688716080))) (.node 53055540720 (.node 52921508640 (.leaf 52843911120) (.leaf 52947374480)) (.node 53267170320 (.leaf 53076703680) (.leaf 53309496240))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 53954152560 (.node 53645752160 (.node 53464691280 (.leaf 53383009680) (.leaf 53542288800)) (.node 53808337440 (.leaf 53697483840) (.leaf 53857243440))) (.node 54085471440 (.node 54048954960 (.leaf 54007873920) (.leaf 54074386080)) (.node 54240666480 (.leaf 54097409520) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 53376008400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 52248996800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 54990775840 (.node 54706251600 (.node 54452296080 (.leaf 54344129840) (.leaf 54473459040)) (.node 54861446640 (.leaf 54772763760) (.leaf 54939044160))) (.node 55445710320 (.node 55205092800 (.leaf 55094239200) (.leaf 55404629280)) (.node 55637421840 (.leaf 55494164880) (.leaf 55715019360))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 56387531200 (.node 56103006960 (.node 55870214400 (.leaf 55849051440) (.leaf 55906971120)) (.node 56258202000 (.leaf 56169519120) (.leaf 56335799520))) (.node 56842465680 (.node 56601848160 (.leaf 56490994560) (.leaf 56801384640)) (.node 57034177200 (.leaf 56890920240) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 55740885200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 57784286560 (.node 57303726480 (.node 57245806800 (.leaf 57137640560) (.leaf 57266969760)) (.node 57654957360 (.leaf 57566274480) (.leaf 57732554880))) (.node 58239221040 (.node 57998603520 (.leaf 57887749920) (.leaf 58198140000)) (.node 58430932560 (.leaf 58287675600) (.leaf 58508530080))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 59684430960 (.node 59051712720 (.node 58663725120 (.leaf 58642562160) (.leaf 58963029840)) (.node 59395358880 (.leaf 59129310240) (.leaf 59594895360))) (.node 60039317520 (.node 59905285440 (.leaf 59827687920) (.leaf 59931151280)) (.node 60526065600 (.leaf 60060480480) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 58534395920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 57111774720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 54318264000 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 49907143440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17925027120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 32 3 15610795200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (32 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 18993134160 =
      [0, 4546301760, 4929724800, 7531524000, 9886836960, 11228817600, 11228817600, 26839612800, 27798170400, 33713840160, 36562125600, 38205367200, 38780501760, 43984100160, 44175811680, 54802107360, 56308412160, 57458681280, 61840658880, 70467677280, 71234523360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 32 3 18993134160 = 15610795200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 32 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 32 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 32 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 32 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 32 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 32 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 32 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 32 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 32 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 32 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 32 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 32 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 32 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 32 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 32 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 32 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 32 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 32 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 32 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 32 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 32 3 20 phases = true := by
  decide +kernel

theorem exactSample_32_3 :
    ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15610795200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 32 3 (by decide) 15610795200 18993134160 phases ?_ phasesBound witnessGap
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
