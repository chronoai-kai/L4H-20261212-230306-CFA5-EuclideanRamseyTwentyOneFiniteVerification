import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 465585120 (.node 317444400 (.node 166280400 (.leaf 89535600) .empty) (.leaf 387987600)) (.node 665121600 (.leaf 646646000) (.leaf 673873200))) (.node 931170240 (.node 831402000 (.leaf 775975200) (.leaf 905304400)) (.node 1027026000 (.leaf 984891600) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1829084400 (.node 1629547920 (.node 1522105200 (.node 1454953500 (.leaf 1437836400) .empty) (.leaf 1600448850)) (.node 1784742960 (.leaf 1745944200) (.leaf 1798851600))) (.node 1995364800 (.node 1939938000 (.leaf 1880247600) (.leaf 1978736760)) (.node 2133931800 (.leaf 2095133040) (.leaf 2144142000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1375592400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2944141200 (.node 2560718160 (.node 2457254800 (.node 2417461200 (.leaf 2222110800) .empty) (.leaf 2494206000)) (.node 2793510720 (.leaf 2715913200) (.leaf 2826766800))) (.node 3103900800 (.node 2993047200 (.leaf 2974571600) (.leaf 3026303280)) (.node 3233230000 (.leaf 3159327600) (.leaf 3259095840))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4073869800 (.node 3782879100 (.node 3637383750 (.node 3491888400 (.leaf 3354951600) .empty) (.leaf 3703518000)) (.node 3957473520 (.leaf 3928374450) (.leaf 4009205200))) (.node 4267863600 (.node 4157010000 (.leaf 4126777200) (.leaf 4208173200)) (.node 4423058640 (.leaf 4323290400) (.leaf 4461857400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3312817200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2161645200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5272066800 (.node 4822131600 (.node 4745386800 (.node 4578253680 (.leaf 4550036400) .empty) (.leaf 4785180400)) (.node 5043838800 (.leaf 4888643760) (.leaf 5154692400))) (.node 5431826400 (.node 5320972800 (.leaf 5302497200) (.leaf 5354228880)) (.node 5561155600 (.leaf 5487253200) (.leaf 5587021440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6337130800 (.node 5965309350 (.node 5819814000 (.node 5682877200 (.leaf 5640742800) .empty) (.leaf 5942336400)) (.node 6110804700 (.leaf 6031443600) (.leaf 6285399120))) (.node 6484935600 (.node 6454702800 (.leaf 6401795400) (.leaf 6466460000)) (.node 6595789200 (.leaf 6536098800) (.leaf 6750984240))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5608184400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7431454800 (.node 7150057200 (.node 7073312400 (.node 6906179280 (.leaf 6877962000) .empty) (.leaf 7113106000)) (.node 7216569360 (.leaf 7189182000) (.leaf 7371764400))) (.node 7648898400 (.node 7599992400 (.leaf 7482618000) (.leaf 7630422800)) (.node 7759752000 (.leaf 7682154480) (.leaf 7815178800))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8438730300 (.node 8270262000 (.node 7968668400 (.node 7936110000 (.leaf 7914947040) .empty) (.leaf 8147739600)) (.node 8359369200 (.leaf 8293234950) (.leaf 8380532160))) (.node 8729721000 (.node 8613324720 (.leaf 8535727200) (.leaf 8665056400)) (.node 8794385600 (.leaf 8782628400) (.leaf 8812861200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7856748900 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6789783000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4472067600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9517107600 (.node 9234104880 (.node 9117708600 (.node 9078909840 (.leaf 8923714800) .empty) (.leaf 9195306120)) (.node 9477982800 (.leaf 9389299920) (.leaf 9505696200))) (.node 9759380400 (.node 9699690000 (.leaf 9544494960) (.leaf 9740530800)) (.node 9927918000 (.leaf 9810543600) (.leaf 9958348400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10621160550 (.node 10242872640 (.node 10143104400 (.node 10087677600 (.leaf 10010080080) .empty) (.leaf 10184674500)) (.node 10296594000 (.leaf 10264035600) (.leaf 10475665200))) (.node 10863652800 (.node 10708457760 (.leaf 10687294800) (.leaf 10766655900)) (.node 10992982000 (.leaf 10974506400) (.leaf 11057646600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9976824000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11717225520 (.node 11406835440 (.node 11191950000 (.node 11140786800 (.leaf 11122311200) .empty) (.leaf 11251640400)) (.node 11445634200 (.leaf 11434222800) (.leaf 11562030480))) (.node 12027615600 (.node 11845033200 (.leaf 11833621800) (.leaf 11872420560)) (.node 12087306000 (.leaf 12068456400) (.leaf 12138469200))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12624519600 (.node 12471030000 (.node 12304749600 (.node 12286274000 (.leaf 12221609400) .empty) (.leaf 12415603200)) (.node 12570798240 (.leaf 12512600100) (.leaf 12591961200))) (.node 25773462000 (.node 12803590800 (.leaf 12658095450) (.leaf 25712996400)) (.node 25839974160 (.leaf 25801175400) (.leaf 25898172300))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12168702000 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11110554000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26438583600 (.node 26189163000 (.node 26136255600 (.node 26106022800 (.leaf 25995169200) .empty) (.leaf 26150364240)) (.node 26334658350 (.leaf 26305559280) (.leaf 26413002000))) (.node 26559514800 (.node 26497270800 (.leaf 26480153700) (.leaf 26512486000)) (.node 26908081200 (.leaf 26771144400) (.leaf 26950215600))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27617662800 (.node 27261234000 (.node 27159132000 (.node 27103705200 (.leaf 27029802800) .empty) (.leaf 27236729520)) (.node 27469522080 (.leaf 27288461200) (.leaf 27547119600))) (.node 28040922000 (.node 27845571600 (.leaf 27768826800) (.leaf 27935107200)) (.node 28101387600 (.leaf 28064436400) (.leaf 28129101000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27003936960 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 28633484880 (.node 28433948400 (.node 28323094800 (.node 28267668000 (.leaf 28226097900) .empty) (.leaf 28414386000)) (.node 28478289840 (.leaf 28464181200) (.leaf 28517088600))) (.node 28766509200 (.node 28731502800 (.leaf 28662583950) (.leaf 28740927600)) (.node 28825196400 (.leaf 28808079300) (.leaf 28840411600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 29797447680 (.node 29487057600 (.node 29357728400 (.node 29331862560 (.leaf 29278141200) .empty) (.leaf 29431630800)) (.node 29616386800 (.leaf 29564655120) (.leaf 29636283600))) (.node 30096752400 (.node 29945588400 (.leaf 29875045200) (.leaf 30030240240)) (.node 30263032800 (.leaf 30173497200) (.leaf 30368847600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 29099070000 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28167899760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25939742400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8864024400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30761874000 (.node 30595593600 (.node 30521691200 (.node 30495825360 (.leaf 30429313200) .empty) (.leaf 30554023500)) (.node 30699518850 (.leaf 30651020400) (.leaf 30742311600))) (.node 30961410480 (.node 30806215440 (.leaf 30792106800) (.leaf 30845014200)) (.node 31059428400 (.leaf 30990509550) (.leaf 31068853200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31814983200 (.node 31593276000 (.node 31168337200 (.node 31153122000 (.leaf 31136004900) .empty) (.leaf 31426995600)) (.node 31685654000 (.leaf 31659788160) (.leaf 31759556400))) (.node 32125373280 (.node 31892580720 (.leaf 31850254800) (.leaf 31964209200)) (.node 32273514000 (.leaf 32202970800) (.leaf 32358165840))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31094434800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 32881949100 (.node 32720287600 (.node 32659426800 (.node 32590958400 (.leaf 32529697200) .empty) (.leaf 32696773200)) (.node 32823750960 (.leaf 32757238800) (.leaf 32849616800))) (.node 33070237200 (.node 32978946000 (.leaf 32923519200) (.leaf 33027444450)) (.node 33120032400 (.leaf 33089799600) (.leaf 33134141040))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 34013579600 (.node 33463930500 (.node 33422360400 (.node 33396778800 (.leaf 33289336080) .empty) (.leaf 33444531120)) (.node 33754921200 (.leaf 33560927400) (.leaf 33921201600))) (.node 34220506320 (.node 34142908800 (.leaf 34087482000) (.leaf 34178180400)) (.node 34453298880 (.leaf 34292134800) (.leaf 34530896400))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 33172939800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32501422800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 35151676560 (.node 34987352400 (.node 34857622800 (.node 34829348400 (.leaf 34686091440) .empty) (.leaf 34918884000)) (.node 35048213200 (.leaf 35024698800) (.leaf 35085164400))) (.node 35251444800 (.node 35187490800 (.leaf 35177542400) (.leaf 35209874700)) (.node 35355370050 (.leaf 35306871600) (.leaf 35398162800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 36249127200 (.node 35772456720 (.node 35724704400 (.node 35617261680 (.leaf 35500865400) .empty) (.leaf 35750286000)) (.node 35888853000 (.leaf 35791856100) (.leaf 36082846800))) (.node 36470834400 (.node 36341505200 (.leaf 36327891600) (.leaf 36415407600)) (.node 36548431920 (.leaf 36506106000) (.leaf 36620060400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 35462066640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 37376138800 (.node 37014017040 (.node 36904467600 (.node 36858822000 (.leaf 36781224480) .empty) (.leaf 36929365200)) (.node 37315278000 (.leaf 37246809600) (.leaf 37352624400))) (.node 37537800300 (.node 37479602160 (.leaf 37413090000) (.leaf 37515416400)) (.node 37683295650 (.leaf 37634797200) (.leaf 37828791000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 38577052800 (.node 38216778600 (.node 38078211600 (.node 38061583560 (.leaf 38052630000) .empty) (.leaf 38100382320)) (.node 38410772400 (.leaf 38255577360) (.leaf 38540101600))) (.node 38798760000 (.node 38669430800 (.leaf 38655817200) (.leaf 38743333200)) (.node 38876357520 (.leaf 38834031600) (.leaf 38947986000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 37945187280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 36747968400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 34601439600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 39704064400 (.node 39341942640 (.node 39232393200 (.node 39186747600 (.leaf 39109150080) .empty) (.leaf 39257290800)) (.node 39643203600 (.leaf 39574735200) (.leaf 39680550000))) (.node 39865725900 (.node 39741015600 (.leaf 39720230550) (.leaf 39843342000)) (.node 40011221250 (.leaf 39962722800) (.leaf 40126086000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 40904978400 (.node 40544704200 (.node 40406137200 (.node 40380555600 (.leaf 40273112880) .empty) (.leaf 40428307920)) (.node 40738698000 (.leaf 40583502960) (.leaf 40868027200))) (.node 41149508400 (.node 41071258800 (.leaf 40997356400) (.leaf 41126685600)) (.node 41275911600 (.leaf 41161957200) (.leaf 41403819600))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 40156716600 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 42171267600 (.node 41902660800 (.node 41585216400 (.node 41560318800 (.leaf 41514673200) .empty) (.leaf 41669868240)) (.node 42048156150 (.leaf 42031990000) (.leaf 42068941200))) (.node 42484642200 (.node 42290648400 (.leaf 42193651500) (.leaf 42454011600)) (.node 42601038480 (.leaf 42549306800) (.leaf 42756233520))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 43603837200 (.node 43325282000 (.node 43195952800 (.node 43066623600 (.leaf 42911428560) .empty) (.leaf 43232904000)) (.node 43477434000 (.leaf 43399184400) (.leaf 43489882800))) (.node 43888244400 (.node 43765001280 (.leaf 43731745200) (.leaf 43842598800)) (.node 43924280400 (.leaf 43913142000) (.leaf 43939595700))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 42872629800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 41437075680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 44521577100 (.node 44376081750 (.node 44230586400 (.node 44101257200 (.leaf 44064306000) .empty) (.leaf 44359915600)) (.node 44463378960 (.leaf 44396866800) (.leaf 44499193200))) (.node 44928964080 (.node 44812567800 (.leaf 44618574000) (.leaf 44877232400)) (.node 45084159120 (.leaf 44971290000) (.leaf 45200555400))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 45931762800 (.node 45653207600 (.node 45560829600 (.node 45394549200 (.leaf 45278152920) .empty) (.leaf 45588543000)) (.node 45817808400 (.leaf 45805359600) (.leaf 45860134320))) (.node 46241067600 (.node 46092926880 (.leaf 46059670800) (.leaf 46170524400)) (.node 46267521300 (.leaf 46252206000) (.leaf 46289905200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 45239354160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 46849502700 (.node 46704007350 (.node 46558512000 (.node 46429182800 (.leaf 46392231600) .empty) (.leaf 46687841200)) (.node 46791304560 (.leaf 46724792400) (.leaf 46827118800))) (.node 47205158000 (.node 47057353200 (.leaf 46946499600) (.leaf 47140493400)) (.node 47299215600 (.leaf 47256889680) (.leaf 47528481000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 48498450000 (.node 48145734000 (.node 47916468600 (.node 47877669840 (.leaf 47722474800) .empty) (.leaf 48133285200)) (.node 48304456200 (.leaf 48188059920) (.leaf 48387596400))) (.node 48720157200 (.node 48617830800 (.leaf 48595446900) (.leaf 48653645040)) (.node 48757108400 (.leaf 48740942250) (.leaf 48886437600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 47567279760 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 46325719440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 43997793840 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 39075894000 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 30392362000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 5 16295479200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 12803590800 =
      [0, 0, 2327925600, 2327925600, 6983776800, 6983776800, 23279256000, 23279256000, 25607181600, 25607181600, 39574735200, 39574735200, 41902660800, 41902660800, 44230586400, 51214363200, 51214363200, 58198140000, 58198140000, 69837768000, 69837768000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 5 12803590800 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 5 20 phases = true := by
  decide +kernel

theorem exactSample_31_5 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 5 (by decide) 16295479200 12803590800 phases ?_ phasesBound witnessGap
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
