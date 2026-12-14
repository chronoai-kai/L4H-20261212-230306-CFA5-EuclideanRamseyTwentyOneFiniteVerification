import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 892371480 (.node 465585120 (.node 214885440 (.node 103463360 (.leaf 58198140) .empty) (.leaf 332560800)) (.node 669278610 (.leaf 520359840) (.leaf 677214720))) (.node 1086365280 (.node 1047566520 (.node 1038612960 (.leaf 931170240) .empty) (.leaf 1064194560)) (.node 1241560320 (.leaf 1200719520) (.leaf 1280359080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2560718160 (.node 2005597440 (.node 1829084400 (.node 1577816240 (.leaf 1463267520) .empty) (.leaf 1904666400)) (.node 2194901280 (.leaf 2069267200) (.leaf 2218376160))) (.node 2972581920 (.node 2793510720 (.leaf 2593974240) (.leaf 2948705760)) (.node 3052169120 (.leaf 3026303280) (.leaf 3171798630))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1396755360 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4057241760 (.node 3782879100 (.node 3325608000 (.node 3259095840 (.leaf 3231708480) .empty) (.leaf 3336693360)) (.node 3939566400 (.leaf 3828144320) (.leaf 4035071040))) (.node 4500656160 (.node 4393959570 (.leaf 4190266080) (.leaf 4401895680)) (.node 4655851200 (.leaf 4617052440) (.leaf 4788875520))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5730278400 (.node 5302497200 (.node 5121436320 (.node 5005040040 (.leaf 4925400480) .empty) (.leaf 5187948480)) (.node 5629347360 (.leaf 5553765360) (.leaf 5671673280))) (.node 6285399120 (.node 5919582240 (.leaf 5793948160) (.leaf 5943057120)) (.node 6673386720 (.leaf 6518191680) (.leaf 6697262880))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4811046240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3174444000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7552825280 (.node 6959272320 (.node 6899124960 (.node 6896479590 (.leaf 6776850080) .empty) (.leaf 6956389440)) (.node 7061374320 (.leaf 7050288960) (.leaf 7507560060))) (.node 7914947040 (.node 7759752000 (.node 7664247360 (.leaf 7656288640) .empty) (.leaf 7781922720)) (.node 8225337120 (.leaf 8126576640) (.leaf 8341733400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 9278446320 (.node 8729721000 (.node 8631231840 (.node 8535727200 (.leaf 8513556480) .empty) (.leaf 8654405760)) (.node 8846117280 (.leaf 8787919140) (.leaf 9027178160))) (.node 9518629120 (.node 9396354240 (.leaf 9354028320) (.leaf 9454959360)) (.node 9644263200 (.leaf 9622092480) (.leaf 9667738080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8380532160 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10683953280 (.node 10475665200 (.node 10398067680 (.node 10242872640 (.leaf 10010080080) .empty) (.leaf 10421943840)) (.node 10621160550 (.leaf 10501531040) (.leaf 10623805920))) (.node 11388928320 (.node 11232241020 (.leaf 10774969920) (.leaf 11380969600)) (.node 11506603680 (.leaf 11484432960) (.leaf 11639628000))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12355912800 (.node 12066414360 (.node 11950018080 (.node 11851257600 (.leaf 11794823040) .empty) (.leaf 11988816840)) (.node 12238237440 (.leaf 12105213120) (.leaf 12260408160))) (.node 12570798240 (.node 12454401960 (.leaf 12379086720) (.leaf 12512600100)) (.node 13003127280 (.leaf 12717825120) (.leaf 13121035200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11678426760 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9777287520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6750984240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 14146624800 (.node 13734761040 (.node 13392419040 (.node 13368944160 (.leaf 13346773440) .empty) (.leaf 13501968480)) (.node 14100577920 (.leaf 13967553600) (.leaf 14122748640))) (.node 14499650880 (.node 14345841510 (.node 14226212000 (.leaf 14200346160) .empty) (.leaf 14348486880)) (.node 15015120120 (.leaf 14956921980) (.leaf 15090435360))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 15674699040 (.node 15403107720 (.node 15231284640 (.node 15209113920 (.leaf 15113609280) .empty) (.leaf 15364308960)) (.node 15575938560 (.leaf 15519504000) (.leaf 15618264480))) (.node 15985089120 (.node 15829894080 (.leaf 15791095320) (.leaf 15962918400)) (.node 16103767680 (.leaf 16080593760) (.leaf 16179082920))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 15105650560 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 17226649440 (.node 16967991040 (.node 16845716160 (.node 16694552160 (.leaf 16442506080) .empty) (.leaf 16848361530)) (.node 17071454400 (.leaf 17047578240) (.leaf 17093625120))) (.node 35384469120 (.node 35306871600 (.leaf 17459442000) (.leaf 35317956960)) (.node 35469120960 (.leaf 35411856480) (.leaf 35511446880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 36574297760 (.node 36049590720 (.node 35752036320 (.node 35694859200 (.leaf 35670983040) .empty) (.leaf 35850054240)) (.node 36141044940 (.leaf 36082846800) (.leaf 36448663680))) (.node 36814480560 (.node 36738898560 (.leaf 36637967520) (.leaf 36781224480)) (.node 37246809600 (.leaf 37180297440) (.leaf 37363205880))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 35617261680 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 16237281060 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 38123205120 (.node 37751193480 (.node 37604952000 (.node 37557199680 (.leaf 37546114320) .empty) (.leaf 37712394720)) (.node 37974286350 (.leaf 37966350240) (.leaf 38048650640))) (.node 38643564960 (.node 38540101600 (.leaf 38311004160) (.leaf 38585366820)) (.node 39042637920 (.leaf 39031552560) (.leaf 39109150080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 39774271680 (.node 39419540160 (.node 39341942640 (.node 39236127840 (.leaf 39193801920) .empty) (.leaf 39395664000)) (.node 39523003520 (.leaf 39476717280) (.leaf 39574735200))) (.node 40362648480 (.node 39865725900 (.leaf 39807527760) (.leaf 40298978720)) (.node 40505905440 (.leaf 40463579520) (.leaf 40539161520))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 39136537440 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 41475874440 (.node 41270795280 (.node 41087886840 (.node 40971490560 (.leaf 40904978400) .empty) (.leaf 41126685600)) (.node 41329632960 (.leaf 41281880640) (.leaf 41437075680))) (.node 41773331600 (.node 41691031200 (.leaf 41510589120) (.leaf 41698967310)) (.node 42035685120 (.leaf 41847886080) (.leaf 42264782560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 43120344960 (.node 42767318880 (.node 42601038480 (.node 42368245920 (.leaf 42310047780) .empty) (.leaf 42756233520)) (.node 42960808800 (.leaf 42833831040) (.leaf 43066623600))) (.node 43498952640 (.node 43247684480 (.leaf 43144221120) (.leaf 43299416160)) (.node 43590406860 (.leaf 43532208720) (.leaf 44023659680))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 42296617440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 40834553760 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 37402004640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 13243310080 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 44812567800 (.node 44263842480 (.node 44201487330 (.node 44188260480 (.leaf 44127123040) .empty) (.leaf 44230586400)) (.node 44629659360 (.leaf 44559234720) (.leaf 44696171520))) (.node 45161756640 (.node 45006561600 (.node 44995476240 (.leaf 44851366560) .empty) (.leaf 45054313920)) (.node 45361293120 (.leaf 45235270080) (.leaf 45415712160))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 46325719440 (.node 45989463520 (.node 45572567040 (.node 45498012560 (.leaf 45458038080) .empty) (.leaf 45760366080)) (.node 46034728740 (.leaf 46021298400) (.leaf 46092926880))) (.node 46685489760 (.node 46491999840 (.leaf 46480914480) (.leaf 46558512000)) (.node 46868902080 (.leaf 46791304560) (.leaf 46972365440))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 45423648270 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 47926168290 (.node 47315087820 (.node 47269141920 (.node 47256889680 (.leaf 47223633600) .empty) (.leaf 47270583360)) (.node 47851804000 (.leaf 47812010400) (.leaf 47912941440))) (.node 48283915680 (.node 48149261160 (.leaf 47955267360) (.leaf 48265657440)) (.node 48420852480 (.leaf 48354340320) (.leaf 48537248760))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 49714144480 (.node 49085974080 (.node 48778994880 (.node 48731242560 (.leaf 48720157200) .empty) (.leaf 48886437600)) (.node 49182719040 (.leaf 49140393120) (.leaf 49485047040))) (.node 50050400400 (.node 49759409700 (.leaf 49745979360) (.leaf 49817607840)) (.node 50216680800 (.leaf 50205595440) (.leaf 50283192960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 48576047520 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 47024097120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 51039768780 (.node 50948314560 (.node 50697046400 (.node 50593583040 (.leaf 50515985520) .empty) (.leaf 50712963840)) (.node 50993822880 (.leaf 50981570640) (.leaf 50995264320))) (.node 51679948320 (.node 51637622400 (.node 51576484960 (.leaf 51536691360) .empty) (.leaf 51650849250)) (.node 51990338400 (.leaf 51873942120) (.leaf 52008596640))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 52907400000 (.node 52455923520 (.node 52300728480 (.node 52261929720 (.leaf 52145533440) .empty) (.leaf 52444838160)) (.node 52611118560 (.leaf 52503675840) (.leaf 52810655040))) (.node 53470660320 (.node 53176471920 (.leaf 53027694720) (.leaf 53438825440)) (.node 53542288800 (.leaf 53484090660) (.leaf 53706612960))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 52079021280 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 54672995520 (.node 54240666480 (.node 54007873920 (.node 53941361760 (.leaf 53930276400) .empty) (.leaf 54134851680)) (.node 54421727360 (.leaf 54318264000) (.leaf 54437644800))) (.node 55375530210 (.node 54764449740 (.leaf 54719945280) (.leaf 55362303360)) (.node 55559824320 (.leaf 55404629280) (.leaf 55598623080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 56535336000 (.node 56180604480 (.node 55986610680 (.node 55870214400 (.leaf 55753818120) .empty) (.leaf 56169519120)) (.node 56284067840 (.leaf 56228356800) (.leaf 56335799520))) (.node 57163506400 (.node 56752375680 (.leaf 56632080960) (.leaf 56901152880)) (.node 57266969760 (.leaf 57195341280) (.leaf 57431293920))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 55715019360 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 53775081360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 50410170720 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 58162325760 (.node 57878050230 (.node 57732554880 (.node 57666042720 (.leaf 57654957360) .empty) (.leaf 57859532640)) (.node 58042944960 (.leaf 57965347440) (.leaf 58146408320))) (.node 59086984320 (.node 58489130700 (.node 58444626240 (.leaf 58397676480) .empty) (.leaf 58786247520)) (.node 59129310240 (.leaf 59100211170) (.leaf 59284505280))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 60260016960 (.node 59905285440 (.node 59711291640 (.node 59594895360 (.leaf 59439700320) .empty) (.leaf 59894200080)) (.node 60008748800 (.leaf 59953037760) (.leaf 60142642560))) (.node 60920022240 (.node 60625833840 (.leaf 60356761920) (.leaf 60888187360)) (.node 61155974880 (.leaf 60991650720) (.leaf 61224443280))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 59323304040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 62213811660 (.node 61767625920 (.node 61584213600 (.node 61457235840 (.leaf 61390723680) .empty) (.leaf 61602731190)) (.node 61887006720 (.leaf 61871089280) (.leaf 62122357440))) (.node 63009186240 (.node 62510928480 (.leaf 62362540240) (.leaf 62853991200)) (.node 63164381280 (.leaf 63047985000) (.leaf 63319576320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 64328344080 (.node 63836893120 (.node 63629966400 (.node 63585624960 (.leaf 63494170740) .empty) (.leaf 63733429760)) (.node 63984697920 (.leaf 63867323520) (.leaf 64081442880))) (.node 64612868320 (.node 64483539120 (.leaf 64350514800) (.leaf 64544800320)) (.node 64716331680 (.leaf 64644703200) (.leaf 64880655840))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 63435972600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 61379638320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 65847038400 (.node 65327412150 (.node 65181916800 (.node 65115404640 (.leaf 65104319280) .empty) (.leaf 65308894560)) (.node 65595770240 (.leaf 65351220480) (.leaf 65611687680))) (.node 66384678360 (.node 66087221200 (.leaf 65938492620) (.leaf 66113087040)) (.node 66695068440 (.leaf 66578672160) (.leaf 66733867200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 67592004480 (.node 67310305920 (.node 67160653560 (.node 67044257280 (.leaf 66889062240) .empty) (.leaf 67218851700)) (.node 67545656640 (.leaf 67354647360) (.leaf 67561574080))) (.node 68075195760 (.node 67806123840 (.leaf 67709378880) (.leaf 68053025040)) (.node 68269481280 (.leaf 68208220080) (.leaf 68337549280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 66772665960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 69320451200 (.node 68906597760 (.node 68806829520 (.node 68673805200 (.leaf 68441012640) .empty) (.leaf 68829000240)) (.node 69052093110 (.leaf 69033575520) (.leaf 69075901440))) (.node 69721371720 (.node 69571719360 (.leaf 69336368640) (.leaf 69663173580)) (.node 69837768000 (.leaf 69811902160) (.leaf 70109359320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 71286255040 (.node 70885334520 (.node 70497346920 (.node 70458548160 (.leaf 70303353120) .empty) (.leaf 70768938240)) (.node 71034986880 (.leaf 70943532660) (.leaf 71270337600))) (.node 71777706000 (.node 71530804800 (.leaf 71316685440) (.leaf 71554613130)) (.node 71932901040 (.leaf 71799876720) (.leaf 72165693600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 70148158080 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 68369384160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 64949124240 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 57499762320 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 44087329440 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 47 8 21572110560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 50593583040 =
      [0, 0, 775975200, 7604556960, 12260408160, 17692234560, 20796135360, 23124060960, 24055231200, 25607181600, 26693546880, 28711082400, 50283192960, 50283192960, 56956579680, 67044257280, 73717644000, 93427414080, 96065729760, 101652751200, 103204701600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 8 50593583040 = 21572110560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 47 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 47 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 47 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 47 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 47 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 47 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 47 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 47 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 47 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 47 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 47 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 47 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 47 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 47 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 47 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 47 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 47 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 47 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 47 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 47 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 47 8 20 phases = true := by
  decide +kernel

theorem exactSample_47_8 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((21572110560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 47 8 (by decide) 21572110560 50593583040 phases ?_ phasesBound witnessGap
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
