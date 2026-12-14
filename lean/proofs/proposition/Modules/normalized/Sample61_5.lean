import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 581981400 (.node 306306000 (.node 166280400 (.node 129329200 (.leaf 105814800) .empty) (.leaf 232792560)) (.node 465585120 (.leaf 387987600) (.leaf 498841200))) (.node 1375592400 (.node 1018467450 (.node 646646000 (.leaf 616215600) .empty) (.leaf 1343034000)) (.node 1474352880 (.leaf 1454953500) (.leaf 1629547920))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2909907000 (.node 2560718160 (.node 2457254800 (.node 2161645200 (.leaf 2059318800) .empty) (.leaf 2494206000)) (.node 2793510720 (.leaf 2715913200) (.leaf 2826766800))) (.node 3670959600 (.node 2974571600 (.leaf 2944141200) (.leaf 3346393050)) (.node 3782879100 (.leaf 3703518000) (.leaf 3957473520))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1662804000 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5154692400 (.node 4822131600 (.node 4489570800 (.node 4387244400 (.leaf 4267863600) .empty) (.leaf 4785180400)) (.node 5043838800 (.leaf 4973295600) (.leaf 5121436320))) (.node 5452246800 (.node 5272066800 (.leaf 5237832600) (.leaf 5302497200)) (.node 5949143200 (.leaf 5674318650) (.leaf 5998885200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7301221200 (.node 6715170000 (.node 6595789200 (.node 6285399120 (.leaf 6110804700) .empty) (.leaf 6641434800)) (.node 7113106000 (.leaf 6817496400) (.leaf 7150057200))) (.node 7565758200 (.node 7449361920 (.leaf 7371764400) (.leaf 7482618000)) (.node 7759752000 (.leaf 7682154480) (.leaf 7780172400))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6031443600 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3990729600 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9145422000 (.node 8613324720 (.node 8359369200 (.node 8326810800 (.leaf 8277068800) .empty) (.leaf 8438730300)) (.node 8923714800 (.leaf 8768519760) (.leaf 8969360400))) (.node 9777287520 (.node 9629146800 (.node 9477982800 (.leaf 9441031600) .empty) (.leaf 9699690000)) (.node 9893683800 (.leaf 9810543600) (.leaf 10010080080))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11473347600 (.node 10941250320 (.node 10654736400 (.node 10604994400 (.leaf 10309384800) .empty) (.leaf 10687294800)) (.node 11251640400 (.leaf 11096445360) (.leaf 11297286000))) (.node 12027615600 (.node 11805908400 (.leaf 11768957200) (.leaf 11957072400)) (.node 12138469200 (.leaf 12105213120) (.leaf 12221609400))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10087677600 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13579566000 (.node 12982662000 (.node 12637310400 (.node 12415603200 (.leaf 12338005680) .empty) (.leaf 12926113200)) (.node 13269175920 (.leaf 13015220400) (.leaf 13424370960))) (.node 14096882800 (.node 13801273200 (.leaf 13625211600) (.leaf 13838224400)) (.node 14284998000 (.leaf 14133834000) (.leaf 14355541200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15597101520 (.node 14965236000 (.node 14665931280 (.node 14594302800 (.leaf 14549535000) .empty) (.leaf 14743528800)) (.node 15254038800 (.leaf 14994579600) (.leaf 15310587600))) (.node 16062686640 (.node 15907491600 (.leaf 15752296560) (.leaf 16004488500)) (.node 16166150000 (.leaf 16129198800) (.leaf 16424808400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14433138720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12266377200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8002244250 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17322505200 (.node 16922228400 (.node 16761064320 (.node 16683466800 (.leaf 16612923600) .empty) (.leaf 16877460600)) (.node 17071454400 (.leaf 16993856880) (.leaf 17293161600))) (.node 18235417200 (.node 17925027120 (.node 17882701200 (.leaf 17638513200) .empty) (.leaf 18080222160)) (.node 18390612240 (.leaf 18332414100) (.leaf 18457124400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 19650430800 (.node 19250154000 (.node 18940849200 (.node 18768900150 (.leaf 18752734000) .empty) (.leaf 19205386200)) (.node 19399380000 (.leaf 19321782480) (.leaf 19621087200))) (.node 20408147760 (.node 20252952720 (.leaf 20210626800) (.leaf 20399979600)) (.node 20563342800 (.leaf 20452489200) (.leaf 20660339700))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18494075600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21882500640 (.node 21533311800 (.node 21096825750 (.node 21080659600 (.leaf 20785050000) .empty) (.leaf 21268774800)) (.node 21649708080 (.leaf 21578079600) (.leaf 21727305600))) (.node 22538552400 (.node 21978356400 (.leaf 21949012800) (.leaf 22447854000)) (.node 22727905200 (.leaf 22580878320) (.leaf 22780414800))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23906005200 (.node 23347724400 (.node 23112975600 (.node 23046463440 (.leaf 22988265300) .empty) (.leaf 23189720400)) (.node 23596700400 (.leaf 23424751350) (.leaf 23861237400))) (.node 24276938400 (.node 24055231200 (.leaf 23977633680) (.leaf 24210426240)) (.node 24866478000 (.leaf 24775779600) (.leaf 25108340400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22891268400 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20718537840 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26233930800 (.node 25675650000 (.node 25440901200 (.node 25374389040 (.leaf 25316190900) .empty) (.leaf 25517646000)) (.node 25924626000 (.leaf 25752676950) (.leaf 26189163000))) (.node 26538351840 (.node 26383156800 (.leaf 26305559280) (.leaf 26421955560)) (.node 26771144400 (.leaf 26577150600) (.leaf 27029802800))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28003575600 (.node 27702314640 (.node 27547119600 (.node 27436266000 (.leaf 27194403600) .empty) (.leaf 27644116500)) (.node 27845571600 (.leaf 27768826800) (.leaf 27873846000))) (.node 28711082400 (.node 28561856400 (.leaf 28517088600) (.leaf 28633484880)) (.node 28905076200 (.leaf 28866277440) (.leaf 29099070000))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27103705200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30173497200 (.node 29875045200 (.node 29616386800 (.node 29522329200 (.leaf 29431630800) .empty) (.leaf 29764191600)) (.node 30030240240 (.leaf 29972042100) (.leaf 30096752400))) (.node 30792106800 (.node 30331501200 (.leaf 30201771600) (.leaf 30595593600)) (.node 30961410480 (.leaf 30845014200) (.leaf 31039008000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32202970800 (.node 31759556400 (.node 31685654000 (.node 31426995600 (.leaf 31233001800) .empty) (.leaf 31700869200)) (.node 31944312400 (.leaf 31850254800) (.leaf 32092117200))) (.node 32501422800 (.node 32358165840 (.leaf 32299967700) (.leaf 32424678000)) (.node 33120032400 (.leaf 32923519200) (.leaf 33366933600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31194203040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29357728400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25219194000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16440974550 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34272238000 (.node 34087482000 (.node 34013579600 (.node 33754921200 (.leaf 33560927400) .empty) (.leaf 34028794800)) (.node 34178180400 (.leaf 34113063600) (.leaf 34191407250))) (.node 34829348400 (.node 34627893300 (.node 34530896400 (.leaf 34420042800) .empty) (.leaf 34686091440)) (.node 35347712400 (.leaf 35251444800) (.leaf 35447958000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 36519332850 (.node 36356720400 (.node 36082846800 (.node 35888853000 (.leaf 35850054240) .empty) (.leaf 36341505200)) (.node 36440989200 (.leaf 36415407600) (.leaf 36506106000))) (.node 37157274000 (.node 36955818900 (.leaf 36858822000) (.leaf 37014017040)) (.node 37505468000 (.leaf 37169212080) (.leaf 37579370400))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35694859200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 38768914800 (.node 38410772400 (.node 38177979840 (.node 38022784800 (.leaf 37775883600) .empty) (.leaf 38216778600)) (.node 38684646000 (.leaf 38669430800) (.leaf 38743333200))) (.node 39283744500 (.node 38847258450 (.leaf 38834031600) (.leaf 39186747600)) (.node 39485199600 (.leaf 39341942640) (.leaf 39497137680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 40997356400 (.node 40505905440 (.node 40103809200 (.node 40054014000 (.leaf 39907296000) .empty) (.leaf 40350710400)) (.node 40622301720 (.leaf 40544704200) (.leaf 40738698000))) (.node 41514673200 (.node 41096840400 (.leaf 41071258800) (.leaf 41175184050)) (.node 41669868240 (.leaf 41611670100) (.leaf 41825063280))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39833393600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 37675638000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43066623600 (.node 42807965200 (.node 42431734800 (.node 42381939600 (.leaf 42235221600) .empty) (.leaf 42734062800)) (.node 42833831040 (.leaf 42821578800) (.leaf 42872629800))) (.node 43701512400 (.node 43424766000 (.node 43399184400 (.leaf 43325282000) .empty) (.leaf 43503109650)) (.node 43939595700 (.leaf 43842598800) (.leaf 43997793840))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45161756640 (.node 45036406800 (.node 44709865200 (.node 44563147200 (.leaf 44463378960) .empty) (.leaf 44759660400)) (.node 45135890800 (.leaf 45061988400) (.leaf 45149504400))) (.node 45727110000 (.node 45394549200 (.leaf 45200555400) (.leaf 45653207600)) (.node 46029438000 (.leaf 45752691600) (.leaf 46325719440))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44152988880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 95713556400 (.node 47364332400 (.node 47037790800 (.node 46791304560 (.leaf 46636109520) .empty) (.leaf 47087586000)) (.node 47463816400 (.leaf 47389914000) (.leaf 47722474800))) (.node 96317921700 (.node 96143327280 (.leaf 96110071200) (.leaf 96298522320)) (.node 96608912400 (.leaf 96397282800) (.leaf 96754407750))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 97578881400 (.node 97384887600 (.node 97274034000 (.node 97190893800 (.leaf 97156659600) .empty) (.leaf 97307290080)) (.node 97466569200 (.leaf 97423686360) (.leaf 97540082640))) (.node 98041482000 (.node 97667060400 (.leaf 97643546000) (.leaf 97772875200)) (.node 98471252880 (.leaf 98437996800) (.leaf 98526027600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 97126229200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 46480914480 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 42161319200 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 99712813200 (.node 99518819400 (.node 98936838000 (.node 98725208400 (.leaf 98645847300) .empty) (.leaf 99454154800)) (.node 99635215680 (.leaf 99601959600) (.leaf 99653122800))) (.node 100100800800 (.node 99971471600 (.node 99906807000 (.leaf 99868008240) .empty) (.leaf 99994986000)) (.node 100618117600 (.leaf 100369407600) (.leaf 100765922400))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 101929885200 (.node 101264763600 (.node 100973772900 (.node 100954373520 (.leaf 100853953200) .empty) (.leaf 101053134000)) (.node 101782080400 (.leaf 101597324400) (.leaf 101846745000))) (.node 102195933840 (.node 101981048400 (.leaf 101963141280) (.leaf 102040738800)) (.node 102322911600 (.leaf 102234732600) (.leaf 102428726400))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 100799178480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 103437494160 (.node 103181878800 (.node 103093848000 (.node 102946043200 (.leaf 102697333200) .empty) (.leaf 103127104080)) (.node 103301698500 (.leaf 103282299120) (.leaf 103381059600))) (.node 104257810800 (.node 103925250000 (.leaf 103592689200) (.leaf 104110006000)) (.node 104368664400 (.leaf 104308974000) (.leaf 104523859440))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 105509804400 (.node 105193138050 (.node 104940435600 (.node 104756652000 (.leaf 104650837200) .empty) (.leaf 105025258800)) (.node 105421773600 (.leaf 105273968800) (.leaf 105455029680))) (.node 105920614800 (.node 105629624100 (.leaf 105610224720) (.leaf 105765419760)) (.node 106437931600 (.leaf 106253175600) (.leaf 106585736400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 104562658200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 102612510000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 107957549700 (.node 106978762800 (.node 106879172400 (.node 106851785040 (.leaf 106696590000) .empty) (.leaf 106890583800)) (.node 107521063650 (.leaf 107084577600) (.leaf 107782955280))) (.node 108581101200 (.node 108248540400 (.leaf 108093345360) (.leaf 108507198800)) (.node 108913662000 (.leaf 108765857200) (.leaf 108964825200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 110421270960 (.node 109412503200 (.node 109218509400 (.node 109207098000 (.leaf 109179710640) .empty) (.leaf 109306688400)) (.node 110086376400 (.leaf 109848989250) (.leaf 110285475300))) (.node 111093782800 (.node 110835124400 (.leaf 110576466000) (.leaf 110909026800)) (.node 111292750800 (.leaf 111241587600) (.leaf 111352441200))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 109024515600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 112749196560 (.node 111740428800 (.node 111624032520 (.node 111546435000 (.leaf 111535023600) .empty) (.leaf 111634614000)) (.node 112414302000 (.leaf 112176914850) (.leaf 112613400900))) (.node 113421708400 (.node 113163050000 (.leaf 112904391600) (.leaf 113236952400)) (.node 113620676400 (.leaf 113569513200) (.leaf 113835561840))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 115749634000 (.node 114941326500 (.node 114068354400 (.node 113962539600 (.leaf 113874360600) .empty) (.leaf 114504840450)) (.node 115232317200 (.leaf 115077122160) (.leaf 115564878000))) (.node 116290465200 (.node 116163487440 (.leaf 115948602000) (.leaf 116202286200)) (.node 117560242800 (.leaf 116396280000) (.leaf 118724205600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 113862949200 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 111507636240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 106636899600 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 98626447920 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33522128640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 5 30263032800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 47722474800 =
      [0, 0, 16295479200, 16295479200, 34918884000, 34918884000, 41902660800, 41902660800, 44230586400, 44230586400, 74493619200, 74493619200, 93117024000, 93117024000, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 130363833600, 130363833600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 5 47722474800 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 5 20 phases = true := by
  decide +kernel

theorem exactSample_61_5 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 5 (by decide) 30263032800 47722474800 phases ?_ phasesBound witnessGap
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
