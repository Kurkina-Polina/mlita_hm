#include <iostream>
#include <vector>
#include <fstream>
#include <sstream>
#include <string>
#include <algorithm>
#include <chrono>
#include <map>

std::vector<std::vector<int>> readFile(std::string& fileName, int& numVariables) {
    int numClauses = 0;
    std::vector<std::vector<int>> clauses;
    std::ifstream inputFile;
    inputFile.open(fileName);
    if (!inputFile.is_open()) {
        throw std::runtime_error("Cannot open file: " + fileName);
    }
    std::string line;
    while (std::getline(inputFile, line)) {
        if (line.empty())
            continue;
        if(line[0] == 'c')
            continue;

        if (line[0] == 'p'){
            std::istringstream iss(line);
            std::string token;
            iss >> token; // читаем "p"
            iss >> token; // читаем "cnf"
            iss >> numVariables;
            iss >> numClauses;
            continue;
        }

        std::istringstream iss(line);
        std::vector<int> clause;
        int literal;

        while (iss >> literal) {
            if (literal == 0) {
                // Конец клаузы
                if (!clause.empty())
                    clauses.push_back(clause);

                break;
            }
            clause.push_back(literal);
        }
    }
    return  clauses;
}

bool is_satisfied(std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    for (int i = 0; i < clauses.size(); i++) {
        bool isSatisfied = false;
        for (int j = 0; j < clauses[i].size(); j++) {
            if (!assignments.contains(abs(clauses[i][j])))
                return false;

            if (clauses[i][j] < 0)
                isSatisfied = isSatisfied || (not assignments[abs(clauses[i][j])]);
            else
                isSatisfied = isSatisfied || assignments[clauses[i][j]];
        }
        if (!isSatisfied)
            return false;
    }
    return true;
}

std::vector<int> findUnitLiterals(std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    std::vector<int> unitLiterals;
    for (int i = 0; i < clauses.size(); i++) {
        int unassignedLiteral = 0;
        bool satisfiedLiteral = false;

        for (int literal : clauses[i]) {
            /* Номер переменной */
            int var = abs(literal);
            bool sign = (literal > 0);

            if (assignments.contains(var)) {
                // Переменная назначена
                satisfiedLiteral = satisfiedLiteral || (sign == assignments[var]);
            }
            else {
                // Переменная не назначена
                if (unassignedLiteral == 0) {
                    unassignedLiteral = literal;  // Первый неназначенный литерал
                } else {
                    // Больше одного неназначенного - не единичная переходим к след клаузе
                    unassignedLiteral = 0;
                    break;
                }
            }
        }

        if (!satisfiedLiteral && unassignedLiteral) {
            unitLiterals.push_back(unassignedLiteral);  // Нашли единичную клаузу
        }
    }
    return unitLiterals;
}

/*Обновляем клаузы */
int updClauses(int literal, std::vector<std::vector<int>>& clauses) {
    int var = abs(literal);
    bool sign = (literal > 0);

    for (int i = clauses.size() - 1; i >= 0; i--) {
        bool clauseSatisfied = false;
        for (int j = clauses[i].size() - 1; j >= 0; j--) {
            int currentLiteral = clauses[i][j];
            int currentVar = abs(currentLiteral);

            if (currentVar == var) {
                if (currentLiteral > 0 == sign) {
                    // Литерал выполнен - вся клауза выполнена
                    clauseSatisfied = true;
                    break;
                }
                // Литерал противоречит - удаляем его
                clauses[i].erase(clauses[i].begin() + j);

            }
        }

        if (clauseSatisfied) {
            // Удаляем выполненную клаузу
            clauses.erase(clauses.begin() + i);
        } else if (clauses[i].empty()) {
            // Пустая клауза = конфликт
            return -1;  // CONFLICT
        }
    }
    return 0;
}

int unitPropagate(int literal, std::vector<std::vector<int>>& clauses, std::map<int, bool>& assignments) {
    int var = abs(literal);
    bool sign = (literal > 0);
    /* если sign = false то переменную надо также установить в ложь чтобы клауза стала верной*/
    assignments[abs(literal)] = sign;

    if (updClauses(literal, clauses) != 0)
        return -1;

    return 0;
}

int pureLiteralAssignment(int numVariables, std::vector<std::vector<int>>& clauses,  std::map<int, bool>& assignments) {
    for (int literal = 1; literal <= numVariables; literal++) {
        // Значение переменной уже задано
        if (assignments.contains(literal))
            continue;

        bool isPureT = true;
        bool isPureF = true;

        for (int i = 0; i < clauses.size(); i++) {

            if (std::find(clauses[i].begin(), clauses[i].end(),  -literal) != clauses[i].end()) {
                isPureT = false;
            }
            if (std::find(clauses[i].begin(), clauses[i].end(),  literal) != clauses[i].end()) {
                isPureF = false;
            }
        }

        // Если ни там ни там ни разу не встретилась значит ее уже нет :)
        if (isPureT && isPureF)
            continue;

        if (isPureT) {
            assignments[literal] = true;
            if (updClauses(literal, clauses) != 0)
                return -1;
        }

        else if (isPureF) {
            assignments[literal] = false;
            if (updClauses(-literal, clauses) != 0)
                return -1;
        }

    }
    return 0;
}

int chooseLiteral(int numVariables, std::map<int, bool> assignments) {
    for (int literal = 1; literal <= numVariables; literal++) {
        if (!assignments.contains(literal)) {
            return abs(literal);
        }
    }
    return -1;
}

bool simpleDPLL(int numVariables, std::vector<std::vector<int>> clauses, std::map<int, bool> assignments) {
    /* для каждой дизъюнкты из одной переменной l в Φ: Φ := unit-propagate(l, Φ);*/
    for (int literal : findUnitLiterals(clauses, assignments)) {
        if (unitPropagate(literal, clauses, assignments) != 0)
            return false;
    }

    if (pureLiteralAssignment(numVariables, clauses, assignments) != 0)
        return false;

    if (is_satisfied(clauses, assignments)) {
        return true;
    }

    int l = chooseLiteral(numVariables, assignments);
    if (l == -1)
        return false;

    assignments[l] = true;
    if (simpleDPLL(numVariables, clauses, assignments))
        return true;

    assignments[abs(l)] = false;
    if (simpleDPLL(numVariables, clauses, assignments))
        return true;

    return false;
}


int main(int argc, char* argv[]){

    if (argc < 2) {
        fprintf(stderr, "Usage: %s [filename]\n", argv[0]);
        return 1;
    }

    std::string fileName = argv[1];
    int numVariables;

    /* Массив клауз. */
    std::vector<std::vector<int>> clauses = readFile(fileName, numVariables);
    /* "Словарь" присвоений переменных. */
    std::map<int, bool> assignments;

    auto start = std::chrono::high_resolution_clock::now();

    int result = simpleDPLL(numVariables, clauses, assignments);

    auto end = std::chrono::high_resolution_clock::now();
    auto duration = std::chrono::duration_cast<std::chrono::milliseconds>(end - start);
    std::ofstream timeFile("results.csv", std::ios::app);
    std::ofstream outfile("time_result.txt");
    timeFile << fileName << "," << numVariables << "," << clauses.size() << ","
         << result << "," << duration.count() << "\n";
    timeFile.close();
    printf("Result: %d\n", result);


    return 0;
}