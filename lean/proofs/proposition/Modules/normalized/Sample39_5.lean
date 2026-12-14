import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 498841200 (.node 317444400 (.node 166280400 (.leaf 0) (.leaf 232792560)) (.node 387987600 (.leaf 332560800) (.leaf 436486050))) (.node 1375592400 (.node 831402000 (.leaf 698377680) (.leaf 1163962800)) (.node 1454953500 (.leaf 1396755360) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1939938000 (.node 1745944200 (.node 1587222000 (.leaf 1574773200) (.leaf 1629547920)) (.node 1862340480 (.leaf 1776574800) .empty)) (.node 2259457200 (.node 2095133040 (.leaf 2036934900) (.leaf 2161645200)) (.node 2494206000 (.leaf 2327925600) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1496523600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3159327600 (.node 2764411650 (.node 2660486400 (.leaf 2645370000) (.leaf 2715913200)) (.node 3026303280 (.leaf 2826766800) .empty)) (.node 3782879100 (.node 3703518000 (.leaf 3491888400) (.leaf 3724680960)) (.node 3915147600 (.leaf 3824449200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4587382800 (.node 4267863600 (.node 4190266080 (.leaf 4073869800) (.leaf 4227022800)) (.node 4489570800 (.leaf 4423058640) .empty)) (.node 4973295600 (.node 4822131600 (.leaf 4655851200) (.leaf 4888643760)) (.node 5043838800 (.leaf 4988412000) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3957473520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2560718160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 6110804700 (.node 5354228880 (.node 5237832600 (.leaf 5154692400) (.leaf 5272066800)) (.node 6052606560 (.leaf 5819814000) .empty)) (.node 6401795400 (.node 6243073200 (.leaf 6152374800) (.leaf 6285399120)) (.node 6554948400 (.leaf 6518191680) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7316337600 (.node 6983776800 (.node 6817496400 (.leaf 6750984240) (.leaf 6915308400)) (.node 7301221200 (.leaf 7216569360) .empty)) (.node 7512850800 (.node 7420262850 (.leaf 7371764400) (.leaf 7482618000)) (.node 7599992400 (.leaf 7565758200) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6595789200 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8613324720 (.node 8480300400 (.node 8380532160 (.leaf 8147739600) (.leaf 8438730300)) (.node 8570998800 (.leaf 8496928440) .empty)) (.node 9005396400 (.node 8729721000 (.leaf 8646580800) (.leaf 8923714800)) (.node 9311702400 (.leaf 9145422000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9893683800 (.node 9748188450 (.node 9644263200 (.leaf 9629146800) (.leaf 9699690000)) (.node 9840776400 (.leaf 9810543600) .empty)) (.node 10612602000 (.node 10010080080 (.leaf 9927918000) (.leaf 10475665200)) (.node 10766655900 (.leaf 10708457760) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9544494960 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7682154480 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5092337250 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11473347600 (.node 11057646600 (.node 10941250320 (.leaf 10898924400) (.leaf 10974506400)) (.node 11333322000 (.leaf 11251640400) .empty)) (.node 11957072400 (.node 11785123350 (.leaf 11639628000) (.leaf 11872420560)) (.node 12138469200 (.leaf 12027615600) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 13094581500 (.node 12803590800 (.node 12255843600 (.leaf 12221609400) (.leaf 12338005680)) (.node 13036383360 (.leaf 12940527600) .empty)) (.node 13302432000 (.node 13226850000 (.leaf 13136151600) (.leaf 13269175920)) (.node 13468712400 (.leaf 13385572200) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 12168702000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 14355541200 (.node 13967553600 (.node 13783770000 (.leaf 13734761040) (.leaf 13801273200)) (.node 14200346160 (.leaf 14113048950) .empty)) (.node 14743528800 (.node 14496627600 (.leaf 14466394800) (.leaf 14549535000)) (.node 15268453200 (.leaf 15131516400) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15766405200 (.node 15597101520 (.node 15464077200 (.leaf 15422507100) (.leaf 15554775600)) (.node 15713497800 (.leaf 15630357600) .empty)) (.node 16062686640 (.node 15907491600 (.leaf 15796638000) (.leaf 15953137200)) (.node 16129198800 (.leaf 16111695600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 15364308960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13579566000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 17071454400 (.node 16794320400 (.node 16528271760 (.leaf 16440974550) (.leaf 16683466800)) (.node 16877460600 (.leaf 16824553200) .empty)) (.node 17692234560 (.node 17575838280 (.leaf 17459442000) (.leaf 17596378800)) (.node 17792002800 (.leaf 17750432700) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 18281062800 (.node 18094330800 (.node 17958283200 (.leaf 17925027120) (.leaf 18041423400)) (.node 18235417200 (.leaf 18124563600) .empty)) (.node 18768900150 (.node 18562143600 (.leaf 18390612240) (.leaf 18623404800)) (.node 19011392400 (.leaf 18856197360) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17882701200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19787367600 (.node 19399380000 (.node 19205386200 (.leaf 19152478800) (.leaf 19321782480)) (.node 19554575040 (.leaf 19496376900) .empty)) (.node 20252952720 (.node 20078358300 (.leaf 20020160160) (.leaf 20210626800)) (.node 20369349000 (.leaf 20286208800) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 21096825750 (.node 20718537840 (.node 20563342800 (.leaf 20452489200) (.leaf 20608988400)) (.node 20951330400 (.leaf 20890069200) .empty)) (.node 21450171600 (.node 21293672400 (.leaf 21184122960) (.leaf 21339318000)) (.node 21533311800 (.leaf 21480404400) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 20422256400 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 19122246000 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 16295479200 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10808226000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 44618574000 (.node 22115293200 (.node 21824302500 (.leaf 21649708080) (.leaf 21882500640)) (.node 44463378960 (.leaf 44299054800) (.leaf 44521577100))) (.node 44928964080 (.node 44781937200 (.leaf 44696171520) (.leaf 44812567800)) (.node 44983738800 (.leaf 44971290000) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 45860134320 (.node 45394549200 (.node 45103558500 (.leaf 45061988400) (.leaf 45182919600)) (.node 45831035250 (.leaf 45727110000) .empty)) (.node 46325719440 (.node 46225951200 (.leaf 46170524400) (.leaf 46241067600)) (.node 46558512000 (.leaf 46392231600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 45006561600 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 47311664400 (.node 47140493400 (.node 46946499600 (.leaf 46849502700) (.leaf 47024097120)) (.node 47256889680 (.leaf 47232385200) .empty)) (.node 47510845200 (.node 47389914000 (.leaf 47334487200) (.leaf 47431484100)) (.node 47722474800 (.leaf 47556194400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 48653645040 (.node 48498450000 (.node 48158960850 (.leaf 48055035600) (.leaf 48188059920)) (.node 48568993200 (.leaf 48553876800) .empty)) (.node 49119230160 (.node 48780622800 (.leaf 48720157200) (.leaf 48886437600)) (.node 49274425200 (.leaf 49177428300) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 47996348400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 46791304560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 49838770800 (.node 49639590000 (.node 49560310800 (.leaf 49468419000) (.leaf 49584815280)) (.node 49717839600 (.leaf 49662412800) .empty)) (.node 50382961200 (.node 50050400400 (.leaf 49884120000) (.leaf 50324274000)) (.node 50515985520 (.leaf 50486886450) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 51505353900 (.node 51108548400 (.node 50896918800 (.leaf 50826375600) (.leaf 51048082800)) (.node 51447155760 (.leaf 51214363200) .empty)) (.node 51912740880 (.node 51679948320 (.leaf 51602350800) (.leaf 51796344600)) (.node 52045765200 (.leaf 52010758800) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 50632381800 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 52960307400 (.node 52710886800 (.node 52378326000 (.leaf 52212045600) (.leaf 52652199600)) (.node 52843911120 (.leaf 52814812050) .empty)) (.node 53376008400 (.node 53224844400 (.leaf 53154301200) (.leaf 53336883600)) (.node 53542288800 (.leaf 53436474000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 54240666480 (.node 54007873920 (.node 53891477640 (.leaf 53833279500) (.leaf 53930276400)) (.node 54124270200 (.leaf 54041130000) .empty)) (.node 54539971200 (.node 54373690800 (.leaf 54338684400) (.leaf 54494622000)) (.node 54980125200 (.leaf 54706251600) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 53775081360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 52166696400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 49352022720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 55664809200 (.node 55288233000 (.node 55142737650 (.leaf 55094239200) (.leaf 55171836720)) (.node 55637421840 (.leaf 55482226800) .empty)) (.node 56103006960 (.node 55764399600 (.leaf 55703934000) (.leaf 55870214400)) (.node 56258202000 (.leaf 56161205100) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56867896800 (.node 56701616400 (.node 56452195800 (.leaf 56369055600) (.leaf 56568592080)) (.node 56822547600 (.leaf 56789132400) .empty)) (.node 57499762320 (.node 57179672550 (.leaf 57034177200) (.leaf 57422164800)) (.node 57810152400 (.leaf 57616158600) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 56335799520 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58586127600 (.node 58198140000 (.node 58031859600 (.leaf 57992734800) (.leaf 58092325200)) (.node 58489130700 (.leaf 58430932560) .empty)) (.node 58780121400 (.node 58677418800 (.leaf 58663725120) (.leaf 58696981200)) (.node 59117058000 (.leaf 58896517680) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60138078000 (.node 59750090400 (.node 59362102800 (.leaf 59195822400) (.leaf 59507598150)) (.node 59944084200 (.leaf 59827687920) .empty)) (.node 60420250800 (.node 60320660400 (.leaf 60293273040) (.leaf 60359785200)) (.node 60758858160 (.leaf 60526065600) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59150473200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57965347440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61478398800 (.node 61024906800 (.node 60991650720 (.leaf 60914053200) (.leaf 61005344400)) (.node 61224443280 (.leaf 61108047000) .empty)) (.node 61835523750 (.node 61567506000 (.leaf 61523748000) (.leaf 61690028400)) (.node 62272009800 (.leaf 62155613520) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63144981900 (.node 62853991200 (.node 62687710800 (.leaf 62621198640) (.leaf 62748176400)) (.node 63086783760 (.leaf 62970387480) .empty)) (.node 63435972600 (.node 63333270000 (.leaf 63241978800) (.leaf 63352832400)) (.node 64017954000 (.leaf 63895431600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62466003600 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 65076102000 (.node 64890926100 (.node 64599935400 (.leaf 64483539120) (.leaf 64793929200)) (.node 65015636400 (.leaf 64949124240) .empty)) (.node 65414709360 (.node 65287731600 (.leaf 65181916800) (.leaf 65348197200)) (.node 65569904400 (.leaf 65472907500) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 67011001200 (.node 66491374950 (.node 65763898200 (.leaf 65680758000) (.leaf 66345879600)) (.node 66927861000 (.leaf 66811464720) .empty)) (.node 67343562000 (.node 67218851700 (.leaf 67121854800) (.leaf 67277049840)) (.node 67509842400 (.leaf 67404027600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65661195600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 64163449350 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60817056300 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 55038812400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 21616452000 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 39 5 19205386200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (39 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 58780121400 =
      [0, 0, 6401795400, 12221609400, 17459442000, 18623404800, 22115293200, 26189163000, 29681051400, 30845014200, 32590958400, 34918884000, 36664828200, 37828791000, 38410772400, 40156716600, 59362102800, 59362102800, 76239563400, 83805321600, 85551265800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 39 5 58780121400 = 19205386200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 39 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 39 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 39 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 39 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 39 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 39 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 39 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 39 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 39 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 39 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 39 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 39 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 39 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 39 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 39 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 39 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 39 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 39 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 39 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 39 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 39 5 20 phases = true := by
  decide +kernel

theorem exactSample_39_5 :
    ramseyMaxGap ((39 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((19205386200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 39 5 (by decide) 19205386200 58780121400 phases ?_ phasesBound witnessGap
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
