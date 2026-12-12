# GeMo

This is a protype algorithm of the algorithm GeMo. One can obtain the clauses set for each signature  by running:

``python main.py test.owl sig_test``

>1. "test.owl" is the path of input ontology;
>2. "sig_test" is the path of input signature, we require this file contain two lines:
>>The first line is all the concept names combined by " ";
> 
>> The second line is all the role names combined by " ".

The result gmStar module is saved in "gmStar.owl". If there is definers left, one can apply LETHE or other existing 
tools on "gmStar.owl" for computing uniform interpolants. LETHE could be find in 
(https://lat.inf.tu-dresden.de/~koopmann/LETHE/).
