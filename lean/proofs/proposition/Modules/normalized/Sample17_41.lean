import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 299304720 (.node 232792560 (.leaf 77597520) (.leaf 261891630)) (.node 387987600 (.leaf 336255920) (.leaf 439719280))) (.node 598609440 (.node 543182640 (.leaf 483492240) (.leaf 581981400)) (.node 640179540 (.leaf 631865520) (.leaf 698377680))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1047566520 (.node 960269310 (.node 892371480 (.leaf 740703600) (.leaf 931170240)) (.node 1030938480 (.leaf 964426320) (.leaf 1036985040))) (.node 1280359080 (.node 1086365280 (.leaf 1056520080) (.leaf 1163962800)) (.node 1319157840 (.leaf 1307219760) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 734191920 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1696060080 (.node 1474352880 (.node 1338557220 (.leaf 1333266480) (.leaf 1396755360)) (.node 1605043440 (.leaf 1590749160) (.leaf 1629547920))) (.node 1841177520 (.node 1784742960 (.leaf 1733011280) (.leaf 1836474640)) (.node 1880247600 (.leaf 1862340480) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 2095133040 (.node 2028620880 (.node 1948106160 (.leaf 1939938000) (.leaf 1978736760)) (.node 2043401360 (.leaf 2036934900) (.leaf 2061876960))) (.node 2327925600 (.node 2137458960 (.leaf 2130947280) (.leaf 2289126840)) (.node 2427693840 (.leaf 2361181680) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1888206320 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 1330243200 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 2735312580 (.node 2677114440 (.node 2560718160 (.leaf 2483120640) (.leaf 2586584000)) (.node 2715913200 (.leaf 2703975120) (.leaf 2726998560))) (.node 2954674800 (.node 2793510720 (.leaf 2760254640) (.leaf 2941651440)) (.node 3026303280 (.leaf 2987504520) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 3425376240 (.node 3233230000 (.node 3129766640 (.leaf 3113600490) (.leaf 3181498320)) (.node 3284961680 (.leaf 3237932880) (.leaf 3336693360))) (.node 3491888400 (.node 3440156720 (.leaf 3433690260) (.leaf 3458632320)) (.node 3534214320 (.leaf 3527702640) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 3092815440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 3879876000 (.node 3778402320 (.node 3724680960 (.leaf 3687924240) (.leaf 3757937040)) (.node 3824449200 (.leaf 3811978170) (.leaf 3830495760))) (.node 4100730480 (.node 4030986960 (.leaf 3957473520) (.leaf 4086802720)) (.node 4132067940 (.leaf 4112668560) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 4556082960 (.node 4384259880 (.node 4338406800 (.leaf 4190266080) (.leaf 4351430160)) (.node 4489570800 (.leaf 4423058640) (.leaf 4510355850))) (.node 4733448720 (.node 4629985360 (.leaf 4578253680) (.leaf 4634688240)) (.node 4830445620 (.leaf 4785180400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 4157010000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 3685882200 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 2433740400 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 5082637560 (.node 4930969680 (.node 4888643760 (.leaf 4855387680) (.leaf 4924458000)) (.node 5005040040 (.leaf 4940375440) (.leaf 5043838800))) (.node 5221204560 (.node 5175157680 (.leaf 5121436320) (.leaf 5208733530)) (.node 5354228880 (.leaf 5276631360) (.leaf 5438880720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 5819814000 (.node 5735162160 (.node 5553765360 (.leaf 5528823300) (.leaf 5587021440)) (.node 5770805040 (.leaf 5748185520) (.leaf 5781015240))) (.node 5975009040 (.node 5907111210 (.leaf 5886326160) (.leaf 5952838320)) (.node 6031443600 (.leaf 5998885200) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 5483558080 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 6479392920 (.node 6252143040 (.node 6227200980 (.leaf 6130204080) (.leaf 6233667440)) (.node 6337130800 (.leaf 6285399120) (.leaf 6440594160))) (.node 6595789200 (.node 6539354640 (.leaf 6518191680) (.leaf 6571913040)) (.node 6684472080 (.leaf 6617959920) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14067321840 (.node 14025751740 (.node 6835636080 (.leaf 6822612720) (.leaf 6983776800)) (.node 14034065760 (.leaf 14031042480) (.leaf 14057089200))) (.node 14277943680 (.node 14102328240 (.leaf 14083949880) (.leaf 14200346160)) (.node 14327323920 (.leaf 14307788880) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 6750984240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 6113867760 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14732443440 (.node 14510736240 (.node 14433138720 (.leaf 14404039650) (.leaf 14445390960)) (.node 14665931280 (.leaf 14623605360) (.leaf 14724129420))) (.node 14880816720 (.node 14782327560 (.leaf 14765699520) (.leaf 14821126320)) (.node 14924589680 (.leaf 14898723840) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15364308960 (.node 15102417330 (.node 15065004240 (.leaf 15028053040) (.leaf 15079784720)) (.node 15234979760 (.leaf 15131516400) (.leaf 15286711440))) (.node 15480705240 (.node 15427797840 (.leaf 15422507100) (.leaf 15464077200)) (.node 15674699040 (.leaf 15597101520) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14976321360 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 15985089120 (.node 15800795010 (.node 15778162400 (.leaf 15724079280) (.leaf 15796638000)) (.node 15907491600 (.leaf 15863150160) (.leaf 15955243920))) (.node 16179082920 (.node 16120884780 (.leaf 16062686640) (.leaf 16162454880)) (.node 16195710960 (.leaf 16185209040) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 16528271760 (.node 16321345040 (.node 16277572080 (.leaf 16231990320) (.leaf 16295479200)) (.node 16424808400 (.leaf 16373076720) (.leaf 16476540080))) (.node 16824553200 (.node 16683466800 (.leaf 16631735120) (.leaf 16761064320)) (.node 16877460600 (.leaf 16860832560) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16217881680 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15704544240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14399882640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 4836912080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 17304246960 (.node 17149051920 (.node 17071454400 (.leaf 16993856880) (.leaf 17101299600)) (.node 17259905520 (.leaf 17193393360) (.leaf 17278381120))) (.node 17459442000 (.node 17351999280 (.leaf 17332464240) (.leaf 17381844480)) (.node 17575838280 (.leaf 17559210240) (.leaf 17592466320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 17991539280 (.node 17821563760 (.node 17692234560 (.leaf 17634036420) (.leaf 17769832080)) (.node 17954126190 (.leaf 17925027120) (.leaf 17976758800))) (.node 18157819680 (.node 18080222160 (.leaf 18028490480) (.leaf 18131953840)) (.node 18221308560 (.leaf 18175726800) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 17628745680 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 18590148720 (.node 18332414100 (.node 18274215960 (.leaf 18268089840) (.leaf 18290844000)) (.node 18468209760 (.leaf 18390612240) (.leaf 18545807280))) (.node 18675136480 (.node 18652503870 (.leaf 18611152560) (.leaf 18656660880)) (.node 18748754640 (.leaf 18729219600) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 19166587440 (.node 18999454320 (.node 18972593640 (.leaf 18856197360) (.leaf 18989221680)) (.node 19025501040 (.leaf 19022477760) (.leaf 19030791780))) (.node 19425245840 (.node 19350881550 (.leaf 19321782480) (.leaf 19388294640)) (.node 19528709200 (.leaf 19476977520) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 18778599840 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 18235417200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 19829693520 (.node 19687599360 (.node 19632172560 (.leaf 19572482160) (.leaf 19670971320)) (.node 19729169460 (.leaf 19720855440) (.leaf 19787367600))) (.node 20053416240 (.node 20020160160 (.leaf 19942562640) (.leaf 20049259230)) (.node 20145510000 (.leaf 20125974960) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 20422256400 (.node 20385977040 (.node 20350970640 (.leaf 20252952720) (.leaf 20369349000)) (.node 20408147760 (.leaf 20396209680) (.leaf 20419233120))) (.node 20679739080 (.node 20485745280 (.leaf 20427547140) (.leaf 20563342800)) (.node 20718537840 (.leaf 20694033360) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 20175355200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 20969237520 (.node 20873732880 (.node 20822001200 (.leaf 20785050000) (.leaf 20834934120)) (.node 20930167440 (.leaf 20925464560) (.leaf 20951330400))) (.node 21125924820 (.node 21067726680 (.leaf 21028927920) (.leaf 21117610800)) (.node 21219937200 (.leaf 21184122960) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 21675573920 (.node 21516683760 (.node 21416915520 (.leaf 21378116760) (.leaf 21450171600)) (.node 21572110560 (.leaf 21522730320) (.leaf 21649708080))) (.node 21815988480 (.node 21792965040 (.leaf 21766104360) (.leaf 21804903120)) (.node 21824302500 (.leaf 21819011760) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 21226448880 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 20747636910 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 19554575040 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 22322219920 (.node 22115293200 (.node 22043664720 (.leaf 21882500640) (.leaf 22076494440)) (.node 22218756560 (.leaf 22181805360) (.leaf 22270488240))) (.node 22373951600 (.node 22348085760 (.leaf 22326922800) (.leaf 22365992880)) (.node 22433851440 (.leaf 22425683280) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 22774872120 (.node 22547622240 (.node 22522680180 (.leaf 22514366160) (.leaf 22529146640)) (.node 22616692560 (.leaf 22580878320) (.leaf 22623204240))) (.node 22900968090 (.node 22813670880 (.leaf 22776914160) (.leaf 22846926960)) (.node 22919485680 (.leaf 22913439120) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 22464482040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 23279256000 (.node 23201658480 (.node 23072329280 (.leaf 23046463440) (.leaf 23189720400)) (.node 23221057860 (.leaf 23212743840) (.leaf 23245999920))) (.node 23512048560 (.node 23440420080 (.leaf 23427396720) (.leaf 23473249800)) (.node 23599345770 (.leaf 23578560720) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 23944377600 (.node 23822438640 (.node 23718975280 (.leaf 23667243600) (.leaf 23723678160)) (.node 23919435540 (.leaf 23874170320) (.leaf 23925902000))) (.node 24029365360 (.node 24013447920 (.leaf 23977633680) (.leaf 24019959600)) (.node 24171627480 (.leaf 24132828720) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 23645072880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 22968865920 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 24527870640 (.node 24310194480 (.node 24264147600 (.leaf 24243682320) (.leaf 24297723450)) (.node 24443218800 (.leaf 24365621280) (.leaf 24516732240))) (.node 24676011360 (.node 24617813220 (.leaf 24572548000) (.leaf 24642755280)) (.node 24824152080 (.leaf 24792407640) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 25087875120 (.node 24975316080 (.node 24870005160 (.leaf 24859794960) (.leaf 24908803920)) (.node 25041828240 (.leaf 24996101130) (.leaf 25063998960))) (.node 25270925680 (.node 25120433520 (.leaf 25115730640) (.leaf 25219194000)) (.node 25322657360 (.leaf 25316190900) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 24837175440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 25660902960 (.node 25426120720 (.node 25410203280 (.leaf 25374389040) (.leaf 25416714960)) (.node 25568382840 (.leaf 25529584080) (.leaf 25607181600))) (.node 25839974160 (.node 25694478810 (.leaf 25684779120) (.leaf 25706949840)) (.node 26014568580 (.leaf 25924626000) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 26460754320 (.node 26266760520 (.node 26220907440 (.leaf 26072766720) (.leaf 26233930800)) (.node 26372071440 (.leaf 26305559280) (.leaf 26438583600))) (.node 26615949360 (.node 26517188880 (.leaf 26484630480) (.leaf 26599613040)) (.node 26771144400 (.leaf 26719412720) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 26039510640 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 25341132960 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 24210426240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 21849244560 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 16894088640 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 17 41 9311702400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (41 * (maximumGapScale / 10) : ℕ) 24908803920 =
      [0, 2327925600, 5121436320, 7449361920, 11639628000, 20951330400, 20951330400, 21416915520, 23279256000, 23744841120, 24676011360, 28400692320, 30728617920, 30728617920, 31659788160, 32590958400, 35384469120, 36315639360, 37246809600, 37246809600, 38643564960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 41 24908803920 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 17 41 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 17 41 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 17 41 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 17 41 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 17 41 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 17 41 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 17 41 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 17 41 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 17 41 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 17 41 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 17 41 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 17 41 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 17 41 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 17 41 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 17 41 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 17 41 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 17 41 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 17 41 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 17 41 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 17 41 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 17 41 20 phases = true := by
  decide +kernel

theorem exactSample_17_41 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((41 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 17 41 (by decide) 9311702400 24908803920 phases ?_ phasesBound witnessGap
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
