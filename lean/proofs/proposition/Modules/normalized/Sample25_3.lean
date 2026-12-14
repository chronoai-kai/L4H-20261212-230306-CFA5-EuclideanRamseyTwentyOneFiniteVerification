import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 290990700 (.node 181060880 (.node 161164080 (.leaf 105814800) .empty) (.leaf 232792560)) (.node 424504080 (.leaf 362121760) (.leaf 447678000))) (.node 631865520 (.node 565353360 (.leaf 543182640) (.leaf 581981400)) (.node 698377680 (.leaf 649368720) (.leaf 801841040))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1296987120 (.node 1163962800 (.node 1054413360 (.node 910007280 (.leaf 872972100) .empty) (.leaf 1060499440)) (.node 1241560320 (.leaf 1206288720) (.leaf 1263731040))) (.node 1557919440 (.node 1425854430 (.leaf 1319157840) (.leaf 1502570160)) (.node 1687746060 (.leaf 1629547920) (.leaf 1821259440))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 853572720 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2198596400 (.node 1978736760 (.node 1939938000 (.node 1895596560 (.leaf 1862340480) .empty) (.leaf 1962108720)) (.node 2046124080 (.leaf 2028620880) (.leaf 2095133040))) (.node 2327925600 (.node 2269727460 (.leaf 2250328080) (.leaf 2306762640)) (.node 2457254800 (.leaf 2451168720) (.leaf 2560718160))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 3026303280 (.node 2715913200 (.node 2660486400 (.node 2638315680 (.leaf 2627230320) .empty) (.leaf 2693742480)) (.node 2899325520 (.leaf 2822609790) (.leaf 2954674800))) (.node 3336693360 (.node 3259095840 (.leaf 3241188720) (.leaf 3292351920)) (.node 3375492120 (.leaf 3358864080) (.leaf 3425376240))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 2603044080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1844433360 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 3854010160 (.node 3703518000 (.node 3647083440 (.node 3595351760 (.leaf 3527702640) .empty) (.leaf 3666482820)) (.node 3724680960 (.leaf 3712428720) (.leaf 3847924080))) (.node 4035071040 (.node 3999799440 (.leaf 3957473520) (.leaf 4023985680)) (.node 4112668560 (.leaf 4057241760) (.leaf 4216131920))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 4755619440 (.node 4655851200 (.node 4477833360 (.node 4423058640 (.leaf 4351430160) .empty) (.leaf 4637944080)) (.node 4694649960 (.leaf 4689107280) (.leaf 4733448720))) (.node 5043838800 (.node 4888643760 (.leaf 4772247480) (.leaf 4924458000)) (.node 5100273360 (.leaf 5063238180) (.leaf 5109184080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 4219365150 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 5612887280 (.node 5420741040 (.node 5354228880 (.node 5250765520 (.leaf 5244679440) .empty) (.leaf 5396554800)) (.node 5453997120 (.leaf 5431826400) (.leaf 5509423920))) (.node 6034699440 (.node 5819814000 (.leaf 5616120510) (.leaf 5874588720)) (.node 6091405320 (.leaf 6085862640) (.leaf 6130204080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 6518191680 (.node 6321213360 (.node 6200747280 (.leaf 6169002840) (.leaf 6285399120)) (.node 6459993540 (.leaf 6401795400) (.leaf 6497028720))) (.node 6784240320 (.node 6750984240 (.leaf 6647520880) (.leaf 6775488720)) (.node 6817496400 (.leaf 6793310160) (.leaf 6828581760))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 6152374800 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 5121436320 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 3491888400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 7526959440 (.node 7271344080 (.node 7216569360 (.node 7012875870 (.leaf 7009642640) .empty) (.leaf 7268301040)) (.node 7482618000 (.leaf 7431454800) (.leaf 7488160680))) (.node 7682154480 (.node 7565758200 (.leaf 7549130160) (.leaf 7597502640)) (.node 7856748900 (.leaf 7717968720) (.leaf 7893784080))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 8406398000 (.node 8180995680 (.node 8147739600 (.node 8004482640 (.leaf 7914947040) .empty) (.leaf 8172244080)) (.node 8214251760 (.leaf 8190065520) (.leaf 8225337120))) (.node 8700621930 (.node 8665056400 (.leaf 8613324720) (.leaf 8668099440)) (.node 8879373360 (.leaf 8828210160) (.leaf 8884916040))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 7901253360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 9311702400 (.node 9114724080 (.node 8994258000 (.node 8962513560 (.leaf 8945885520) .empty) (.leaf 9078909840)) (.node 9290539440 (.leaf 9253504260) (.leaf 9298008720))) (.node 9611007120 (.node 9544494960 (.leaf 9401238000) (.leaf 9577751040)) (.node 9699690000 (.leaf 9622092480) (.leaf 9803153360))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 10359268920 (.node 10276128720 (.node 10097377290 (.node 10061811760 (.leaf 10010080080) .empty) (.leaf 10209616560)) (.node 10320470160 (.leaf 10281671400) (.leaf 10342640880))) (.node 10511479440 (.node 10475665200 (.leaf 10391013360) (.leaf 10501531040)) (.node 10682591920 (.leaf 10650259620) (.leaf 10687294800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 9838548720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 8923714800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 11235304080 (.node 11007762480 (.node 10941250320 (.node 10797993360 (.leaf 10708457760) .empty) (.leaf 10974506400)) (.node 11096445360 (.leaf 11018847840) (.leaf 11199908720))) (.node 11494132650 (.node 11406835440 (.leaf 11324673360) (.leaf 11491487280)) (.node 11672884080 (.leaf 11606371920) (.leaf 11678426760))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 12084050160 (.node 11898286400 (.node 11787768720 (.node 11756024280 (.leaf 11739396240) .empty) (.leaf 11872420560)) (.node 12047014980 (.leaf 11908234800) (.leaf 12079347280))) (.node 12221609400 (.node 12105213120 (.leaf 12091519440) (.leaf 12194748720)) (.node 12371261760 (.leaf 12338005680) (.leaf 12415603200))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 11717225520 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 13003127280 (.node 12888242640 (.node 12721428720 (.node 12596664080 (.leaf 12493200720) .empty) (.leaf 12803590800)) (.node 12901608720 (.leaf 12890888010) (.leaf 12958785840))) (.node 13184524080 (.node 13075182120 (.leaf 13069639440) (.leaf 13113980880)) (.node 13295041760 (.leaf 13269175920) (.leaf 13304990160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 13812358560 (.node 13579566000 (.node 13480805520 (.leaf 13476102640) (.leaf 13501968480)) (.node 13734761040 (.leaf 13591504080) (.leaf 13768017120))) (.node 13993419440 (.node 13889956080 (.leaf 13878018000) (.leaf 13967553600)) (.node 14118184080 (.leaf 14025751740) (.leaf 14200346160))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 13443770340 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 12481262640 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 10694764080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 6850752480 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 14581279440 (.node 14399882640 (.node 14355541200 (.node 14298364080 (.leaf 14287643370) .empty) (.leaf 14394339960)) (.node 14471937480 (.leaf 14466394800) (.leaf 14510736240))) (.node 14872858000 (.node 14748093360 (.leaf 14665931280) (.leaf 14840525700)) (.node 14976321360 (.leaf 14898723840) (.leaf 14988259440))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 30495825360 (.node 30388382640 (.node 30340630320 (.node 15131516400 (.leaf 15098260320) .empty) (.leaf 30362801040)) (.node 30418227840 (.leaf 30396057120) (.leaf 30453499440))) (.node 30806215440 (.node 30599288720 (.leaf 30524924430) (.leaf 30786816060)) (.node 31027922640 (.leaf 30961410480) (.leaf 31077806760))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 15053918880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 31478727280 (.node 31279968720 (.node 31212110160 (.node 31194203040 (.leaf 31116605520) .empty) (.leaf 31235284080)) (.node 31368797460 (.leaf 31297666400) (.leaf 31426995600))) (.node 31726300320 (.node 31553973360 (.leaf 31498624080) (.leaf 31659788160)) (.node 31759556400 (.leaf 31737385680) (.leaf 31785138000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 32424678000 (.node 31921679790 (.node 31865193360 (.node 31850254800 (.leaf 31814983200) .empty) (.leaf 31892580720)) (.node 32202970800 (.leaf 31996044080) (.leaf 32358165840))) (.node 32590958400 (.node 32491190160 (.leaf 32474562120) (.leaf 32513360880)) (.node 32654447280 (.leaf 32632039440) (.leaf 32676724080))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 31792812480 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 31094434800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 33134141040 (.node 32950728720 (.node 32875482640 (.node 32823750960 (.leaf 32765552820) .empty) (.leaf 32895379440)) (.node 33056543520 (.leaf 32978946000) (.leaf 33123055680))) (.node 33247010160 (.node 33181893360 (.leaf 33156311760) (.leaf 33211738560)) (.node 33289336080 (.leaf 33261948720) (.leaf 33318435150))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 34162308180 (.node 33887945520 (.node 33821433360 (.node 33793719960 (.leaf 33754921200) .empty) (.leaf 33871317480)) (.node 33987713760 (.leaf 33910116240) (.leaf 34051202640))) (.node 34343028720 (.node 34272238000 (.leaf 34220506320) (.leaf 34292134800)) (.node 34375701360 (.leaf 34347484080) (.leaf 34453298880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 33392799440 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 34789554800 (.node 34643765520 (.node 34578648720 (.node 34553067120 (.leaf 34530896400) .empty) (.leaf 34608493920)) (.node 34686091440 (.leaf 34658704080) (.leaf 34715190510))) (.node 35218188720 (.node 35151676560 (.leaf 34865162640) (.leaf 35190475320)) (.node 35284700880 (.leaf 35268072840) (.leaf 35288613360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 35739784080 (.node 35559063540 (.node 35447958000 (.leaf 35384469120) (.leaf 35500865400)) (.node 35668993360 (.leaf 35617261680) (.leaf 35688890160))) (.node 35883310320 (.node 35772456720 (.leaf 35744239440) (.leaf 35850054240)) (.node 35927651760 (.leaf 35916566400) (.leaf 35949822480))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 35306871600 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 34519811040 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 32694421760 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 36614944080 (.node 36261918000 (.node 36111945870 (.node 36082846800 (.leaf 36055459440) .empty) (.leaf 36186310160)) (.node 36548431920 (.leaf 36367371040) (.leaf 36587230680))) (.node 36703626960 (.node 36681456240 (.leaf 36664828200) (.leaf 36685368720)) (.node 36844713360 (.leaf 36781224480) (.leaf 36858822000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 37372159440 (.node 37246809600 (.node 37140994800 (.node 37065748720 (.leaf 37014017040) .empty) (.leaf 37169212080)) (.node 37313321760 (.leaf 37280065680) (.leaf 37324407120))) (.node 37658673360 (.node 37479602160 (.leaf 37406088720) (.leaf 37583065520)) (.node 37799691930 (.leaf 37764126400) (.leaf 37945187280))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 36955818900 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 38462504080 (.node 38241468720 (.node 38082124080 (.node 38061583560 (.leaf 38011699440) .empty) (.leaf 38177979840)) (.node 38352574260 (.leaf 38255577360) (.leaf 38410772400))) (.node 38676821040 (.node 38565967440 (.leaf 38537750160) (.leaf 38643564960)) (.node 38712033360 (.leaf 38710077120) (.leaf 38721162480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 39380741400 (.node 39055428720 (.node 38876357520 (.leaf 38802844080) (.leaf 38979820880)) (.node 39196447290 (.leaf 39160881760) (.leaf 39341942640))) (.node 39574735200 (.node 39458338920 (.leaf 39408454800) (.leaf 39478879440)) (.node 39638224080 (.leaf 39600601040) (.leaf 39652332720))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 38768914800 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 37983986040 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 40117917840 (.node 40040320320 (.node 39934505520 (.node 39859259440 (.leaf 39807527760) .empty) (.leaf 39962722800)) (.node 40106832480 (.leaf 40073576400) (.leaf 40108788720))) (.node 40469148720 (.node 40273112880 (.leaf 40165670160) (.leaf 40452184080)) (.node 40738698000 (.leaf 40593202650) (.leaf 40777496760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 41437075680 (.node 41146084980 (.node 41034979440 (.node 40997356400 (.leaf 40855094280) .empty) (.leaf 41049088080)) (.node 41256014800 (.leaf 41204283120) (.leaf 41320679400))) (.node 41669868240 (.node 41505544080 (.leaf 41470331760) (.leaf 41514673200)) (.node 41865904080 (.leaf 41848939440) (.leaf 41989958010))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 40805210160 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 42833831040 (.node 42445843440 (.node 42394111760 (.node 42201965520 (.leaf 42174252120) .empty) (.leaf 42431734800)) (.node 42601038480 (.leaf 42542840340) (.leaf 42652770160))) (.node 43014891920 (.node 42902299440 (.leaf 42867087120) (.leaf 42911428560)) (.node 43124821740 (.leaf 43066623600) (.leaf 43235927280))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 43828490160 (.node 43532208720 (.node 43465696560 (.leaf 43386713370) (.leaf 43493409960)) (.node 43598720880 (.leaf 43571007480) (.leaf 43818722640))) (.node 44049525520 (.node 43939595700 (.leaf 43842598800) (.leaf 43997793840)) (.node 44197330320 (.leaf 44152988880) (.leaf 44230586400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 43245694800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 42135453360 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 39749329620 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 35975404080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 14284998000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 25 3 13634992800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 10974506400 =
      [0, 465585120, 532097280, 3126071520, 4955155920, 5354228880, 18989221680, 18989221680, 19255270320, 24942060000, 25407645120, 27436266000, 27569290320, 30296288880, 33455616480, 41769636480, 42102197280, 44064306000, 46525255920, 53010191520, 53209728000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 3 10974506400 = 13634992800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 25 3 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 25 3 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 25 3 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 25 3 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 25 3 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 25 3 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 25 3 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 25 3 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 25 3 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 25 3 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 25 3 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 25 3 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 25 3 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 25 3 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 25 3 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 25 3 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 25 3 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 25 3 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 25 3 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 25 3 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 25 3 20 phases = true := by
  decide +kernel

theorem exactSample_25_3 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((13634992800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 25 3 (by decide) 13634992800 10974506400 phases ?_ phasesBound witnessGap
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
