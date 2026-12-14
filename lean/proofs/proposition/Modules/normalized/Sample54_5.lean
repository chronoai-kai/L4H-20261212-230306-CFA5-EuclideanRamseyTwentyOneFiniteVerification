import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 740703600 (.node 498841200 (.node 68468400 (.leaf 0) (.leaf 290990700)) (.node 698377680 (.leaf 529074000) .empty)) (.node 1662804000 (.node 1163962800 (.leaf 931170240) (.leaf 1330243200)) (.node 1862340480 (.leaf 1745944200) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2793510720 (.node 2327925600 (.node 2161645200 (.leaf 2021619600) (.leaf 2238390000)) (.node 2618916300 (.leaf 2396394000) .empty)) (.node 3026303280 (.node 2826766800 (.leaf 2807204400) (.leaf 2856999600)) (.node 3491888400 (.leaf 3068629200) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1880247600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 4566315600 (.node 4349545200 (.node 4190266080 (.leaf 4073869800) (.leaf 4208173200)) (.node 4489570800 (.leaf 4423058640) .empty)) (.node 5135130000 (.node 4946841900 (.leaf 4655851200) (.leaf 5121436320)) (.node 5184925200 (.leaf 5154692400) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6750984240 (.node 5986094400 (.node 5653533600 (.leaf 5396554800) (.leaf 5819814000)) (.node 6518191680 (.leaf 6401795400) .empty)) (.node 6983776800 (.node 6894241200 (.leaf 6817496400) .empty) (.node 7449361920 (.leaf 7252383600) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5354228880 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3658168800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8314020000 (.node 7724480400 (.node 7512850800 (.leaf 7482618000) (.leaf 7682154480)) (.node 8147739600 (.leaf 7981459200) .empty)) (.node 9145422000 (.node 8846117280 (.leaf 8637829200) (.leaf 9078909840)) (.node 9311702400 (.leaf 9222166800) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10010080080 (.node 9810543600 (.node 9777287520 (.leaf 9580309200) (.leaf 9790981200)) (.node 9893683800 (.leaf 9840776400) .empty)) (.node 10475665200 (.node 10201791600 (.leaf 10052406000) (.leaf 10309384800)) (.node 10965754800 (.leaf 10641945600) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9544494960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 11908234800 (.node 11550092400 (.node 11406835440 (.leaf 11348637300) (.leaf 11473347600)) (.node 11872420560 (.leaf 11639628000) .empty)) (.node 12221609400 (.node 12105213120 (.leaf 11957072400) (.leaf 12168702000)) (.node 12529717200 (.leaf 12338005680) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 13967553600 (.node 13734761040 (.node 13501968480 (.leaf 12803590800) (.leaf 13676562900)) (.node 13878018000 (.leaf 13801273200) .empty)) (.node 14284998000 (.node 14236160400 (.leaf 14200346160) .empty) (.node 14496627600 (.leaf 14433138720) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 12637310400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11174042880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7463055600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 15364308960 (.node 14965236000 (.node 14665931280 (.leaf 14632675200) (.leaf 14857642800)) (.node 15254038800 (.leaf 15131516400) .empty)) (.node 16129198800 (.node 16004488500 (.leaf 15464077200) (.leaf 16062686640)) (.node 16528271760 (.leaf 16295479200) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 16993856880 (.node 16877460600 (.node 16761064320 (.leaf 16612923600) (.leaf 16824553200)) (.node 16960600800 (.leaf 16922228400) .empty)) (.node 17581964400 (.node 17293161600 (.leaf 17185568400) (.leaf 17459442000)) (.node 17692234560 (.leaf 17596378800) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 16564086000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 19088989920 (.node 18856197360 (.node 18457124400 (.leaf 18332414100) (.leaf 18623404800)) (.node 18940849200 (.leaf 18892011600) .empty)) (.node 19288526400 (.node 19205386200 (.leaf 19152478800) (.leaf 19250154000)) (.node 19621087200 (.leaf 19321782480) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 20951330400 (.node 20660339700 (.node 20020160160 (.leaf 19924304400) (.leaf 20119928400)) (.node 20785050000 (.leaf 20718537840) .empty)) (.node 21268774800 (.node 21219937200 (.leaf 21184122960) .empty) (.node 21480404400 (.leaf 21416915520) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 19787367600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 17792002800 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 22447854000 (.node 22115293200 (.node 21616452000 (.leaf 21578079600) (.leaf 21870248400)) (.node 22348085760 (.leaf 22252230000) .empty)) (.node 23512048560 (.node 23279256000 (.leaf 23112975600) (.leaf 23385070800)) (.node 23596700400 (.leaf 23547862800) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 24580155600 (.node 23944377600 (.node 23861237400 (.leaf 23744841120) (.leaf 23906005200)) (.node 24443218800 (.leaf 24198174000) .empty)) (.node 24990966000 (.node 24775779600 (.leaf 24676011360) .empty) (.node 25607181600 (.leaf 25440901200) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 23611816800 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 26272303200 (.node 26072766720 (.node 25924626000 (.leaf 25839974160) (.leaf 25939742400)) (.node 26233930800 (.leaf 26189163000) .empty)) (.node 27062135100 (.node 26771144400 (.leaf 26592073200) (.leaf 27003936960)) (.node 27318891600 (.leaf 27103705200) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 28517088600 (.node 28252551600 (.node 28040922000 (.leaf 27935107200) (.leaf 28167899760)) (.node 28486458000 (.leaf 28267668000) .empty)) (.node 28919998800 (.node 28600228800 (.leaf 28561856400) .empty) (.node 29331862560 (.leaf 29099070000) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 27768826800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 25712996400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 21533311800 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 14549535000 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 30580477200 (.node 30263032800 (.node 29564655120 (.leaf 29431630800) (.leaf 29646817200)) (.node 30495825360 (.leaf 30368847600) .empty)) (.node 30889782000 (.node 30814383600 (.leaf 30595593600) (.leaf 30845014200)) (.node 31426995600 (.leaf 31247924400) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 32696773200 (.node 31974742800 (.node 31759556400 (.leaf 31717986300) (.leaf 31892580720)) (.node 32590958400 (.leaf 32385553200) .empty)) (.node 33172939800 (.node 32908402800 (.leaf 32823750960) (.leaf 32923519200)) (.node 33289336080 (.leaf 33217707600) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 31659788160 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 34686091440 (.node 34045911900 (.node 33754921200 (.leaf 33575850000) (.leaf 33987713760)) (.node 34220506320 (.leaf 34087482000) .empty)) (.node 35024698800 (.node 34813069200 (.leaf 34713478800) (.leaf 34918884000)) (.node 35151676560 (.leaf 35102667600) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 36373837500 (.node 36082846800 (.node 35750286000 (.leaf 35500865400) (.leaf 35903775600)) (.node 36315639360 (.leaf 36261918000) .empty)) (.node 37014017040 (.node 36548431920 (.leaf 36415407600) .empty) (.node 37140994800 (.leaf 37041404400) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 35251444800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 33422360400 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 38078211600 (.node 37579370400 (.node 37430593200 (.leaf 37352624400) (.leaf 37479602160)) (.node 37945187280 (.leaf 37828791000) .empty)) (.node 38643564960 (.node 38410772400 (.leaf 38231701200) (.leaf 38589843600)) (.node 38876357520 (.leaf 38743333200) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 79615055520 (.node 79239006000 (.node 39468920400 (.leaf 39369330000) (.leaf 39574735200)) (.node 79597148400 (.leaf 79315750800) .empty)) (.node 80147152800 (.node 79814592000 (.leaf 79731451800) (.leaf 79847848080)) (.node 80525062800 (.leaf 80313433200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 39341942640 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 81477396000 (.node 81186405300 (.node 80779018320 (.leaf 80736692400) (.leaf 80978554800)) (.node 81416134800 (.leaf 81408927600) .empty)) (.node 81942981120 (.node 81643676400 (.leaf 81566931600) (.leaf 81925074000)) (.node 82142517600 (.leaf 82059377400) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 83306480400 (.node 82874151360 (.node 82641358800 (.leaf 82475078400) (.leaf 82852988400)) (.node 83106943920 (.leaf 83064618000) .empty)) (.node 83736853200 (.node 83572529040 (.leaf 83514330900) .empty) (.node 83805321600 (.leaf 83744060400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 82175773680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 80546225760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 37246809600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 84969284400 (.node 84470443200 (.node 84270906720 (.leaf 84252999600) (.leaf 84387303000)) (.node 84611142000 (.leaf 84503699280) .empty)) (.node 85434869520 (.node 85202076960 (.leaf 85180914000) (.leaf 85392543600)) (.node 86133247200 (.leaf 85634406000) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 86939067600 (.node 86715228600 (.node 86580925200 (.leaf 86475589200) (.leaf 86598832320)) (.node 86831624880 (.leaf 86798368800) .empty)) (.node 87720469200 (.node 87508839600 (.leaf 87297210000) (.leaf 87530002560)) (.node 87962331600 (.leaf 87762795120) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 86465808000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 89043154200 (.node 88803514800 (.node 88461172800 (.leaf 88228380240) (.leaf 88793733600)) (.node 88926757920 (.leaf 88908850800) .empty)) (.node 89625135600 (.node 89159550480 (.leaf 89126294400) (.leaf 89266993200)) (.node 89857928160 (.leaf 89836765200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 91121659200 (.node 90360270000 (.node 90090720720 (.leaf 90048394800) (.leaf 90290257200)) (.node 90789098400 (.leaf 90556305840) .empty)) (.node 91371079800 (.node 91236776400 (.leaf 91131440400) .empty) (.node 91487476080 (.leaf 91454220000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89916126300 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 88032344400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 92618182800 (.node 92185853760 (.node 91953061200 (.leaf 91594918800) (.leaf 92164690800)) (.node 92418646320 (.leaf 92244051900) .empty)) (.node 93699005400 (.node 93117024000 (.leaf 92884231440) (.leaf 93449584800)) (.node 93922844400 (.leaf 93870176400) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 95212157040 (.node 94648554000 (.node 94513779360 (.leaf 94492616400) (.leaf 94571977500)) (.node 94946108400 (.leaf 94746571920) .empty)) (.node 96026931000 (.node 95777510400 (.leaf 95444949600) .empty) (.node 96198102000 (.leaf 96143327280) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 94280986800 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 97540082640 (.node 96899903100 (.node 96820542000 (.leaf 96608912400) (.leaf 96841704960)) (.node 97274034000 (.leaf 96976479600) .empty)) (.node 98526027600 (.node 98105436000 (.leaf 97772875200) (.leaf 98354856600)) (.node 98936838000 (.leaf 98578695600) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 100682782200 (.node 99868008240 (.node 99227828700 (.leaf 99169630560) (.leaf 99601959600)) (.node 100433361600 (.leaf 100100800800) .empty)) (.node 101476393200 (.node 101264763600 (.leaf 100906621200) .empty) (.node 102428726400 (.leaf 101497556160) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 99148467600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 96250770000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 91542250800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 84147663600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 29390060700 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 54 5 25470244800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 32385553200 =
      [0, 5751345600, 6572966400, 10818007200, 15199984800, 18075657600, 18075657600, 43545902400, 45599954400, 56281024800, 60389128800, 62580117600, 63812548800, 72302630400, 72713440800, 92158466400, 93390897600, 95855760000, 103250347200, 117080964000, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 5 32385553200 = 25470244800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 54 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 54 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 54 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 54 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 54 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 54 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 54 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 54 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 54 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 54 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 54 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 54 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 54 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 54 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 54 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 54 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 54 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 54 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 54 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 54 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 54 5 20 phases = true := by
  decide +kernel

theorem exactSample_54_5 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25470244800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 54 5 (by decide) 25470244800 32385553200 phases ?_ phasesBound witnessGap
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
