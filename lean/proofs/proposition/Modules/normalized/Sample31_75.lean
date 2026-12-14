import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 529074000 (.node 387987600 (.node 290990700 (.node 232792560 (.leaf 166280400) .empty) (.leaf 342342000)) (.node 447678000 (.leaf 436486050) (.leaf 498841200))) (.node 740703600 (.node 626749200 (.leaf 581981400) (.leaf 698377680)) (.node 814773960 (.leaf 775975200) (.leaf 931170240))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1343034000 (.node 1319157840 (.node 1163962800 (.leaf 969969000) .empty) (.leaf 1330243200)) (.node 1474352880 (.leaf 1454953500) (.leaf 1496523600))) (.node 1776574800 (.node 1711710000 (.leaf 1681279600) (.leaf 1745944200)) (.node 1939938000 (.leaf 1862340480) (.leaf 2059318800))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 952333200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2618916300 (.node 2457254800 (.node 2198596400 (.node 2161645200 (.leaf 2133931800) .empty) (.leaf 2327925600)) (.node 2511709200 (.leaf 2494206000) (.leaf 2560718160))) (.node 2826766800 (.node 2670267600 (.leaf 2645370000) (.leaf 2715913200)) (.node 2909907000 (.leaf 2856999600) (.leaf 2954674800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3628825200 (.node 3259095840 (.node 3103900800 (.node 3068629200 (.leaf 3026303280) .empty) (.leaf 3233230000)) (.node 3491888400 (.leaf 3297894600) (.leaf 3621217600))) (.node 3802278480 (.node 3670959600 (.leaf 3658168800) (.leaf 3782879100)) (.node 3957473520 (.leaf 3824449200) (.leaf 4009205200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2993047200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2095133040 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4761666000 (.node 4526522000 (.node 4461857400 (.node 4423058640 (.leaf 4267863600) .empty) (.leaf 4489570800)) (.node 4587382800 (.leaf 4566315600) (.leaf 4655851200))) (.node 4888643760 (.node 4801346550 (.leaf 4785180400) (.leaf 4822131600)) (.node 4973295600 (.leaf 4946841900) (.leaf 5043838800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 5625820200 (.node 5431826400 (.node 5320972800 (.node 5282600400 (.leaf 5184925200) .empty) (.leaf 5396554800)) (.node 5574769200 (.leaf 5561155600) (.leaf 5587021440))) (.node 5998885200 (.node 5956750800 (.leaf 5819814000) (.leaf 5965309350)) (.node 6130204080 (.leaf 6110804700) (.leaf 6152374800))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5154692400 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 6854447600 (.node 6595789200 (.node 6466460000 (.node 6309903600 (.leaf 6285399120) .empty) (.leaf 6484935600)) (.node 6789783000 (.leaf 6750984240) (.leaf 6817496400))) (.node 7089591600 (.node 6915308400 (.leaf 6894241200) (.leaf 6983776800)) (.node 7216569360 (.leaf 7129272150) (.leaf 7274767500))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 7815178800 (.node 7630422800 (.node 7526959440 (.node 7512850800 (.leaf 7371764400) .empty) (.leaf 7610526000)) (.node 7682154480 (.leaf 7648898400) (.leaf 7759752000))) (.node 7953745800 (.node 7889081200 (.leaf 7873866000) (.leaf 7914947040)) (.node 8147739600 (.leaf 8031343320) (.leaf 8293234950))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7301221200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6177956400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4157010000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9078909840 (.node 8794385600 (.node 8505882000 (.node 8480300400 (.leaf 8438730300) .empty) (.leaf 8613324720)) (.node 8832423600 (.leaf 8812861200) (.leaf 8923714800))) (.node 9222166800 (.node 9145422000 (.leaf 9117708600) (.leaf 9205887600)) (.node 9372963600 (.leaf 9311702400) (.leaf 9417517200))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10117522800 (.node 9854885040 (.node 9629146800 (.node 9602693100 (.leaf 9544494960) .empty) (.leaf 9699690000)) (.node 10010080080 (.leaf 9976824000) (.leaf 10108098000))) (.node 10242872640 (.node 10201791600 (.leaf 10143104400) (.leaf 10217006800)) (.node 10475665200 (.leaf 10281671400) (.leaf 10734323600))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9457197750 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11550092400 (.node 11251640400 (.node 11096445360 (.node 10941250320 (.leaf 10833807600) .empty) (.leaf 11160349200)) (.node 11473347600 (.leaf 11322183600) (.leaf 11533813200))) (.node 23512048560 (.node 23408585200 (.leaf 11639628000) (.leaf 23445536400)) (.node 23611816800 (.leaf 23547862800) (.leaf 23667243600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24288023760 (.node 24006732750 (.node 23925902000 (.node 23895471600 (.leaf 23861237400) .empty) (.leaf 23977633680)) (.node 24264147600 (.leaf 24152228100) (.leaf 24276938400))) (.node 24676011360 (.node 24565741200 (.leaf 24443218800) (.leaf 24654848400)) (.node 24831206400 (.leaf 24775779600) (.leaf 24854029200))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23744841120 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 10808226000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25316190900 (.node 25159503600 (.node 25078107600 (.node 25025200200 (.leaf 24908803920) .empty) (.leaf 25108340400)) (.node 25219194000 (.leaf 25170695550) (.leaf 25300875600))) (.node 25736510800 (.node 25440901200 (.leaf 25374389040) (.leaf 25529584080)) (.node 25812586800 (.leaf 25773462000) (.leaf 25875788400))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 26771144400 (.node 26334658350 (.node 26189163000 (.node 26072766720 (.leaf 25995169200) .empty) (.leaf 26253827600)) (.node 26512486000 (.leaf 26480153700) (.leaf 26615949360))) (.node 27181954800 (.node 27103705200 (.leaf 26982774000) (.leaf 27159132000)) (.node 27236729520 (.leaf 27194403600) (.leaf 27288461200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 25939742400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 27857509680 (.node 27547119600 (.node 27487429200 (.node 27469522080 (.leaf 27436266000) .empty) (.leaf 27498621150)) (.node 27676448800 (.leaf 27644116500) (.leaf 27702314640))) (.node 28203714000 (.node 28140512400 (.leaf 28064436400) (.leaf 28167899760)) (.node 28323094800 (.leaf 28267668000) (.leaf 28363935600))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28887440400 (.node 28633484880 (.node 28517088600 (.node 28433948400 (.leaf 28400692320) .empty) (.leaf 28581753200)) (.node 28766509200 (.leaf 28711082400) (.leaf 28840411600))) (.node 29487057600 (.node 29310699600 (.leaf 29099070000) (.leaf 29431630800)) (.node 29616386800 (.leaf 29564655120) (.leaf 29681051400))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 28382785200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 27353125800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24866478000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8406398000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30495825360 (.node 30030240240 (.node 29875045200 (.node 29815354800 (.leaf 29797447680) .empty) (.leaf 29930472000)) (.node 30185435280 (.leaf 30057627600) (.leaf 30340630320))) (.node 30710710800 (.node 30595593600 (.leaf 30521691200) (.leaf 30651020400)) (.node 30761874000 (.leaf 30728617920) (.leaf 30845014200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 31685654000 (.node 31215366000 (.node 31039008000 (.node 31003736400 (.leaf 30961410480) .empty) (.leaf 31094434800)) (.node 31582190640 (.leaf 31426995600) (.leaf 31638625200))) (.node 31892580720 (.node 31814983200 (.leaf 31717986300) (.leaf 31863481650)) (.node 32008977000 (.leaf 31944312400) (.leaf 32092117200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 30909678800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 32823750960 (.node 32385553200 (.node 32258397600 (.node 32202970800 (.leaf 32162130000) .empty) (.leaf 32322351600)) (.node 32461629200 (.leaf 32424678000) (.leaf 32668555920))) (.node 32978946000 (.node 32881949100 (.leaf 32849616800) (.leaf 32897264400)) (.node 33038636400 (.leaf 33027444450) (.leaf 33089799600))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 33921201600 (.node 33422360400 (.node 33344110800 (.node 33331662000 (.leaf 33289336080) .empty) (.leaf 33366933600)) (.node 33754921200 (.leaf 33543291600) (.leaf 33910116240))) (.node 34272238000 (.node 34045911900 (.leaf 33933992400) (.leaf 34191407250)) (.node 34336902600 (.leaf 34302668400) (.leaf 34453298880))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 33172939800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 32125373280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 35209874700 (.node 34789554800 (.node 34686091440 (.node 34650277200 (.leaf 34586323200) .empty) (.leaf 34752603600)) (.node 35085164400 (.leaf 34996481520) (.leaf 35151676560))) (.node 35417725200 (.node 35355370050 (.leaf 35306871600) (.leaf 35366562000)) (.node 35500865400 (.leaf 35447958000) (.leaf 35617261680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 36249127200 (.node 35871217200 (.node 35750286000 (.node 35694859200 (.leaf 35672036400) .empty) (.leaf 35850054240)) (.node 36082846800 (.leaf 35960324400) (.leaf 36238041840))) (.node 36519332850 (.node 36373837500 (.leaf 36261918000) (.leaf 36393236880)) (.node 36600163600 (.leaf 36548431920) (.leaf 36630594000))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 35659587600 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 37117480400 (.node 36978202800 (.node 36858822000 (.node 36781224480 (.leaf 36695458800) .empty) (.leaf 36897620760)) (.node 37052815800 (.leaf 37014017040) (.leaf 37080529200))) (.node 37537800300 (.node 37413090000 (.leaf 37246809600) (.leaf 37479602160)) (.node 37589151600 (.leaf 37564254000) (.leaf 37634797200))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 38216778600 (.node 37987513200 (.node 37873558800 (.node 37828791000 (.leaf 37775883600) .empty) (.leaf 37945187280)) (.node 38177979840 (.leaf 38022784800) (.leaf 38199142800))) (.node 38577052800 (.node 38540101600 (.leaf 38410772400) (.leaf 38547709200)) (.node 38701763100 (.leaf 38589843600) (.leaf 38721162480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 37745650800 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 36664828200 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 34530896400 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 39380741400 (.node 39109150080 (.node 38992753800 (.node 38928089200 (.leaf 38876357520) .empty) (.leaf 39075894000)) (.node 39306128400 (.leaf 39186747600) (.leaf 39341942640))) (.node 39574735200 (.node 39445406000 (.leaf 39408454800) (.leaf 39485199600)) (.node 39741015600 (.leaf 39704064400) (.leaf 39758518800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 40315438800 (.node 40073576400 (.node 39917077200 (.node 39892179600 (.leaf 39865725900) .empty) (.leaf 39962722800)) (.node 40201484400 (.leaf 40103809200) (.leaf 40239856800))) (.node 40505905440 (.node 40480039600 (.leaf 40350710400) (.leaf 40493653200)) (.node 40738698000 (.leaf 40544704200) (.leaf 40868027200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 39807527760 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 41514673200 (.node 41049088080 (.node 40917769200 (.node 40904978400 (.leaf 40884193350) .empty) (.leaf 41029688700)) (.node 41204283120 (.leaf 41071258800) (.leaf 41403819600))) (.node 41773331600 (.node 41708667000 (.leaf 41669868240) (.leaf 41736380400)) (.node 41834192400 (.leaf 41813125200) (.leaf 41902660800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 42549306800 (.node 42290648400 (.node 42193651500 (.node 42135453360 (.leaf 42048156150) .empty) (.leaf 42220105200)) (.node 42431734800 (.leaf 42401502000) (.leaf 42529410000))) (.node 42734062800 (.node 42601038480 (.leaf 42567782400) (.leaf 42678636000)) (.node 42807965200 (.leaf 42792750000) (.leaf 42833831040))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 42008475600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 40875634800 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 43713269600 (.node 43399184400 (.node 43325282000 (.node 43212118950 (.leaf 43066623600) .empty) (.leaf 43357614300)) (.node 43532208720 (.leaf 43424766000) (.leaf 43556713200))) (.node 44036592600 (.node 43842598800 (.leaf 43731745200) (.leaf 43997793840)) (.node 44101257200 (.leaf 44064306000) (.leaf 44114190120))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 44548030800 (.node 44336401200 (.node 44230586400 (.node 44162118000 (.leaf 44141050800) .empty) (.leaf 44291847600)) (.node 44463378960 (.leaf 44376081750) (.leaf 44521577100))) (.node 44857335600 (.node 44759660400 (.leaf 44618574000) (.leaf 44773769040)) (.node 44895708000 (.leaf 44877232400) (.leaf 44928964080))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 44124771600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 45685539900 (.node 45200555400 (.node 45135890800 (.node 45120675600 (.leaf 45061988400) .empty) (.leaf 45161756640)) (.node 45540044550 (.leaf 45394549200) (.leaf 45653207600))) (.node 46015329360 (.node 45752691600 (.leaf 45727110000) (.leaf 45860134320)) (.node 46079233200 (.leaf 46059670800) (.leaf 46170524400))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 47037790800 (.node 46558512000 (.node 46452697200 (.node 46392231600 (.leaf 46364518200) .empty) (.leaf 46468976400)) (.node 46875956400 (.leaf 46664326800) (.leaf 46946499600))) (.node 47364332400 (.node 47256889680 (.leaf 47101694640) (.leaf 47354907600)) (.node 47463816400 (.leaf 47389914000) (.leaf 47722474800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 46325719440 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 45036406800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 42872629800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 38743333200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 29764191600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 31 75 17459442000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (75 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 1163962800, 1163962800, 10475665200, 10475665200, 13967553600, 16295479200, 16295479200, 23279256000, 23279256000, 24443218800, 24443218800, 34918884000, 34918884000, 43066623600, 43066623600, 51214363200, 51214363200, 68673805200, 68673805200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 75 11639628000 = 17459442000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 31 75 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 31 75 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 31 75 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 31 75 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 31 75 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 31 75 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 31 75 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 31 75 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 31 75 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 31 75 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 31 75 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 31 75 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 31 75 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 31 75 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 31 75 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 31 75 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 31 75 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 31 75 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 31 75 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 31 75 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 31 75 20 phases = true := by
  decide +kernel

theorem exactSample_31_75 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((17459442000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 31 75 (by decide) 17459442000 11639628000 phases ?_ phasesBound witnessGap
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
