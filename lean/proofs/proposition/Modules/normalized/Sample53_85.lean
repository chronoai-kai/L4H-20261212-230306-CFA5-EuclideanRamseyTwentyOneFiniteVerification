import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 673873200 (.node 387987600 (.node 129329200 (.node 105814800 (.leaf 61261200) .empty) (.leaf 258658400)) (.node 581981400 (.leaf 447678000) (.leaf 665121600))) (.node 1163962800 (.node 853572720 (.node 831402000 (.leaf 740703600) .empty) (.leaf 997682400)) (.node 1629547920 (.leaf 1437836400) (.leaf 1681279600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2826766800 (.node 2405523120 (.node 2122520400 (.node 2059318800 (.leaf 1939938000) .empty) (.leaf 2133931800)) (.node 2618916300 (.leaf 2494206000) (.leaf 2715913200))) (.node 3362559200 (.node 3200897700 (.leaf 3159327600) (.leaf 3233230000)) (.node 3670959600 (.leaf 3491888400) (.leaf 3685882200))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1810608800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4761666000 (.node 4267863600 (.node 4190266080 (.node 4126777200 (.leaf 3957473520) .empty) (.leaf 4219365150)) (.node 4655851200 (.leaf 4423058640) (.leaf 4724319600))) (.node 5154692400 (.node 4988412000 (.leaf 4785180400) (.leaf 5043838800)) (.node 5282600400 (.leaf 5237832600) (.leaf 5320972800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6337130800 (.node 6031443600 (.node 5509423920 (.node 5487253200 (.leaf 5409003600) .empty) (.leaf 5819814000)) (.node 6256300050 (.leaf 6207801600) (.leaf 6285399120))) (.node 6715170000 (.node 6595789200 (.leaf 6554948400) (.leaf 6666332400)) (.node 6789783000 (.leaf 6750984240) (.leaf 6894241200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5396554800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3724680960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7856748900 (.node 7482618000 (.node 7167560400 (.node 7150057200 (.leaf 7113106000) .empty) (.leaf 7274767500)) (.node 7759752000 (.leaf 7526959440) (.leaf 7815178800))) (.node 8505882000 (.node 8326810800 (.node 8147739600 (.leaf 7889081200) .empty) (.leaf 8341733400)) (.node 8665056400 (.leaf 8613324720) (.leaf 8695486800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9810543600 (.node 9441031600 (.node 9380170800 (.node 9311702400 (.leaf 9078909840) .empty) (.leaf 9417517200)) (.node 9544494960 (.leaf 9477982800) (.leaf 9644263200))) (.node 10217006800 (.node 9938451600 (.leaf 9893683800) (.leaf 10052406000)) (.node 10687294800 (.leaf 10630860240) (.leaf 10863652800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8846117280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11805908400 (.node 11406835440 (.node 11322183600 (.node 10992982000 (.leaf 10941250320) .empty) (.leaf 11348637300)) (.node 11473347600 (.leaf 11445634200) (.leaf 11550092400))) (.node 11981970000 (.node 11930618700 (.leaf 11872420560) (.leaf 11957072400)) (.node 12182810640 (.leaf 12138469200) (.leaf 12415603200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13734761040 (.node 13269175920 (.node 13048635600 (.node 12949086150 (.leaf 12666654000) .empty) (.leaf 13161733200)) (.node 13501968480 (.leaf 13385572200) (.leaf 13661247600))) (.node 14096882800 (.node 13838224400 (.leaf 13801273200) (.leaf 13967553600)) (.node 14200346160 (.leaf 14133834000) (.leaf 14300114400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12544932400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 10912151250 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7061374320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15796638000 (.node 15390174800 (.node 15286711440 (.node 14986021050 (.leaf 14773374000) .empty) (.leaf 15343146000)) (.node 15648833200 (.leaf 15519504000) (.leaf 15752296560))) (.node 16129198800 (.node 16004488500 (.node 15978034800 (.leaf 15953137200) .empty) (.leaf 16062686640)) (.node 16385014800 (.leaf 16205943600) (.leaf 16461759600))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 17304246960 (.node 16942125200 (.node 16637821200 (.node 16612923600 (.leaf 16586469900) .empty) (.leaf 16794320400)) (.node 17200783600 (.leaf 17071454400) (.leaf 17247812400))) (.node 17996655600 (.node 17817584400 (.leaf 17575838280) (.leaf 17882701200)) (.node 18290844000 (.leaf 18041423400) (.leaf 18390612240))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16528271760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19593373800 (.node 19239620400 (.node 18856197360 (.node 18623404800 (.leaf 18494075600) .empty) (.leaf 19088989920)) (.node 19429225200 (.leaf 19321782480) (.leaf 19542322800))) (.node 20119928400 (.node 19924304400 (.leaf 19641872250) (.leaf 20046026000)) (.node 20175355200 (.leaf 20154934800) (.leaf 20408147760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 21268774800 (.node 21040866000 (.node 20785050000 (.node 20660339700 (.leaf 20633886000) .empty) (.leaf 20822001200)) (.node 21145324200 (.leaf 21117610800) (.leaf 21184122960))) (.node 21727305600 (.node 21649708080 (.leaf 21597976400) (.leaf 21678807150)) (.node 21960098160 (.leaf 21903663600) (.leaf 22115293200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 20452489200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 18457124400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 23112975600 (.node 22780414800 (.node 22652506800 (.node 22614134400 (.leaf 22538552400) .empty) (.leaf 22697274600)) (.node 22946695200 (.leaf 22891268400) (.leaf 23046463440))) (.node 23279256000 (.node 23173441200 (.leaf 23149926800) (.leaf 23210787600)) (.node 23744841120 (.leaf 23512048560) (.leaf 23895471600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24831206400 (.node 24443218800 (.node 24249225000 (.node 24210426240 (.leaf 23977633680) .empty) (.leaf 24264147600)) (.node 24734209500 (.leaf 24701877200) (.leaf 24775779600))) (.node 25440901200 (.node 25219194000 (.leaf 25108340400) (.leaf 25316190900)) (.node 25696717200 (.leaf 25529584080) (.leaf 25801175400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23925902000 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26559514800 (.node 26305559280 (.node 26036010000 (.node 25995169200 (.leaf 25875788400) .empty) (.leaf 26253827600)) (.node 26383156800 (.leaf 26334658350) (.leaf 26497270800))) (.node 27103705200 (.node 26771144400 (.leaf 26648622000) (.leaf 27081534480)) (.node 27194403600 (.leaf 27181954800) (.leaf 27269985600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28167899760 (.node 27676448800 (.node 27487429200 (.node 27436266000 (.leaf 27353125800) .empty) (.leaf 27547119600)) (.node 27829292400 (.leaf 27805778000) (.leaf 27935107200))) (.node 28464181200 (.node 28371593250 (.leaf 28323094800) (.leaf 28400692320)) (.node 28866277440 (.leaf 28633484880) (.leaf 28905076200))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27308358000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25839974160 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 22373951600 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14549535000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 29972042100 (.node 29431630800 (.node 29357728400 (.node 29228399200 (.leaf 29099070000) .empty) (.leaf 29390060700)) (.node 29875045200 (.leaf 29764191600) (.leaf 29913843960))) (.node 30531639600 (.node 30457026600 (.node 30408528150 (.leaf 30185435280) .empty) (.leaf 30468438000)) (.node 30780349600 (.leaf 30651020400) (.leaf 30909678800))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32143280400 (.node 31759556400 (.node 31593276000 (.node 31426995600 (.leaf 31153122000) .empty) (.leaf 31737385680)) (.node 31925836800 (.leaf 31850254800) (.leaf 32008977000))) (.node 32978946000 (.node 32485143600 (.leaf 32202970800) (.leaf 32529697200)) (.node 33142309200 (.leaf 33120032400) (.leaf 33289336080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30961410480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 34420042800 (.node 34045911900 (.node 33754921200 (.node 33522128640 (.leaf 33463930500) .empty) (.leaf 33987713760)) (.node 34220506320 (.leaf 34087482000) (.leaf 34389810000))) (.node 35187490800 (.node 34530896400 (.leaf 34439605200) (.leaf 35064379350)) (.node 35366562000 (.leaf 35306871600) (.leaf 35500865400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 72997095600 (.node 72602179650 (.node 72398486160 (.node 36082846800 (.leaf 35916566400) .empty) (.leaf 72553681200)) (.node 72694767600 (.leaf 72631278720) (.leaf 72864071280))) (.node 73150585200 (.node 73096863840 (.leaf 73038665700) (.leaf 73135662600)) (.node 73562448960 (.leaf 73329656400) (.leaf 73620647100))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35617261680 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33422360400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 74881606800 (.node 74105631600 (.node 73994778000 (.node 73964545200 (.leaf 73795241520) .empty) (.leaf 74014340400)) (.node 74699024400 (.leaf 74639114550) (.leaf 74762226000))) (.node 75657582000 (.node 75191996880 (.node 75075600600 (.leaf 74941297200) .empty) (.leaf 75491301600)) (.node 75990142800 (.leaf 75823862400) (.leaf 76239563400))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 77694516900 (.node 77300823600 (.node 76715730000 (.node 76676049450 (.leaf 76433557200) .empty) (.leaf 77209532400)) (.node 77519922480 (.leaf 77350618800) (.leaf 77652946800))) (.node 78276498300 (.node 77985507600 (.leaf 77752715040) (.leaf 78218300160)) (.node 78451092720 (.leaf 78318068400) (.leaf 78598119600))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 76373866800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 80313433200 (.node 79597148400 (.node 79265866680 (.node 79255285200 (.leaf 78761482800) .empty) (.leaf 79537458000)) (.node 79980872400 (.leaf 79731451800) (.leaf 80147152800))) (.node 81271990800 (.node 81089408400 (.leaf 80779018320) (.leaf 81208789200)) (.node 81331900650 (.leaf 81283402200) (.leaf 81554993520))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 82835352600 (.node 82382700400 (.node 82308798000 (.node 81976237200 (.leaf 81956674800) .empty) (.leaf 82350368100)) (.node 82641358800 (.leaf 82512029600) (.leaf 82820430000))) (.node 83339736480 (.node 83106943920 (.leaf 82874151360) (.leaf 83276247600)) (.node 83417334000 (.leaf 83368835550) (.leaf 83572529040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 81865383600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 78620396400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 73662217200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 84470443200 (.node 84252999600 (.node 84063980000 (.node 83934650800 (.leaf 83911136400) .empty) (.leaf 84193309200)) (.node 84387303000 (.leaf 84304162800) (.leaf 84432070800))) (.node 84658894320 (.node 84558474000 (.node 84546025200 (.leaf 84479194800) .empty) (.leaf 84636723600)) (.node 84969284400 (.leaf 84803004000) (.leaf 85091806800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 86210844720 (.node 85745259600 (.node 85486601200 (.node 85434869520 (.leaf 85243158000) .empty) (.leaf 85615930400)) (.node 85900454640 (.leaf 85864640400) (.leaf 85939253400))) (.node 86632088400 (.node 86424237900 (.leaf 86299527600) (.leaf 86521234800)) (.node 86964649200 (.leaf 86909222400) (.leaf 87006219300))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 85180914000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88073185200 (.node 87762795120 (.node 87491203800 (.node 87476281200 (.leaf 87297210000) .empty) (.leaf 87530002560)) (.node 87995587680 (.leaf 87932098800) (.leaf 88024686750))) (.node 88566987600 (.node 88461172800 (.leaf 88228380240) (.leaf 88529641200)) (.node 88793733600 (.leaf 88590502000) (.leaf 88849160400))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 89780330640 (.node 89214325200 (.node 89126294400 (.node 89087922000 (.leaf 89043154200) .empty) (.leaf 89201876400)) (.node 89366477200 (.leaf 89314745520) (.leaf 89625135600))) (.node 90090720720 (.node 90013123200 (.leaf 89836765200) (.leaf 90061621650)) (.node 90401110800 (.leaf 90142452400) (.leaf 90471654000))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 88960014000 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 87038551600 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 91332281040 (.node 90955378800 (.node 90699562800 (.node 90622818000 (.leaf 90595104600) .empty) (.leaf 90918427600)) (.node 91080089100 (.leaf 90972882000) (.leaf 91287939600))) (.node 91620500400 (.node 91585494000 (.leaf 91565073600) (.leaf 91603872360)) (.node 91694402800 (.leaf 91662070500) (.leaf 91816124400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 92884231440 (.node 92418646320 (.node 92147055000 (.node 92132132400 (.leaf 92098556550) .empty) (.leaf 92311203600)) (.node 92500808400 (.leaf 92470378000) (.leaf 92651438880))) (.node 93349816560 (.node 93246353200 (.leaf 93117024000) (.leaf 93283304400)) (.node 93615865200 (.leaf 93449584800) (.leaf 93699005400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 91953061200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 95212157040 (.node 94668974400 (.node 94436181840 (.node 93922844400 (.leaf 93857727600) .empty) (.leaf 94492616400)) (.node 95127505200 (.leaf 94798303600) (.leaf 95153958900))) (.node 95677742160 (.node 95355414000 (.leaf 95278669200) (.leaf 95611230000)) (.node 95762394000 (.leaf 95735940300) (.leaf 95787291600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 97074497520 (.node 96397282800 (.node 96220924800 (.node 96091595600 (.leaf 95988132240) .empty) (.leaf 96350254000)) (.node 96754407750 (.leaf 96471975600) (.leaf 96967054800))) (.node 97540082640 (.node 97307290080 (.leaf 97190893800) (.leaf 97466569200)) (.node 97643546000 (.leaf 97606594800) (.leaf 97772875200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 95943790800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 93743773200 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 90556305840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 83805321600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 28919998800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 85 28866277440) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (85 * (maximumGapScale / 10) : ℕ) 75191996880 =
      [0, 4190266080, 8380532160, 17226649440, 23744841120, 28400692320, 35850054240, 64716331680, 64716331680, 70303353120, 73096863840, 81477396000, 89857928160, 95444949600, 106153407360, 107084577600, 108015747840, 109878088320, 116396280000, 120120960960, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 85 75191996880 = 28866277440 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 85 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 85 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 85 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 85 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 85 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 85 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 85 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 85 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 85 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 85 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 85 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 85 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 85 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 85 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 85 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 85 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 85 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 85 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 85 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 85 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 85 20 phases = true := by
  decide +kernel

theorem exactSample_53_85 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((85 : ℕ) : ℝ)/10) =
      ((28866277440 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 85 (by decide) 28866277440 75191996880 phases ?_ phasesBound witnessGap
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
